#pragma once
#include "price.hpp"
#include <iostream>
#include <iomanip>
#include <chrono>
using namespace std;

inline I rat(double i){return I(i)/1000;}
const I eta=rat(1570);
const double sc[7]={825,545,2,447,177,323,350};
I S(I y){
    I b[7];for(int j=0;j<7;j++)b[j]=rat(sc[j]);
    // mean-value enclosure of Bernstein polynomial
    auto calc=[&](I y0){
        I z[7];for(int j=0;j<7;j++)z[j]=b[j];
        for(int k=6;k>=1;--k)for(int j=0;j<k;j++)z[j]=z[j]+y0*(z[j+1]-z[j]);
        return z[0];
    };
    I D[6];for(int j=0;j<6;j++)D[j]=6*(b[j+1]-b[j]);
    for(int k=5;k>=1;--k)for(int j=0;j<k;j++){
        I a=(1-I(y.l))*D[j]+I(y.l)*D[j+1];
        I c=(1-I(y.r))*D[j]+I(y.r)*D[j+1];
        D[j]=I(min(a.l,c.l),max(a.r,c.r));
    }
    return calc(y.mid())+D[0]*(y-y.mid());
}
struct Small{
    const Price& tab;
    long long count=0,pass=0,skip=0;
    int top=0;
    double worst[2]={-1.e30,-1.e30};
    std::array<I,5> record[2]{};
    void report(int id)const{
        require(worst[id]>-1.e30,"missing small diagnostic");
        auto [r,y,w,a0,a1]=record[id];
        cout<<"  small_leaf "<<id<<" "<<hexfloat
            <<r.l<<" "<<r.r<<" "<<y.l<<" "<<y.r<<" "<<w.l<<" "<<w.r
            <<" upper "<<a0.r<<" "<<a1.r<<defaultfloat<<endl;
    }
    void visit(I r,I Y,I w,bool tail,int depth){
        require(count<10000000,"small domain subdivision limit");
        count++;top=max(top,depth);
        I v=tail?I(0,expo(-24).r):unit(expi(-r));
        I x=w+Y;
        if((v*x).l>w.r || (2*v*isq(x)).l>w.r)return ++skip,void();
        I V=relfrac(pos(6*v));
        I p=::ratio(v*Y,w);
        p.r=min(p.r,up(1-v.l));
        if(p.empty())return ++skip,void();
        I Z=tail?I(0,(25*expo(-24)).r):unit((1+r)*v);
        I F=1-Z,H=inv(alpha+Z);
        I D=(tail?I(0,(24*expo(-24)).r):r*v)*(isq(H)-tau);
        I P=H+tau*(Y-F);
        I T=tail?I(0):v*(tab.avg(r)+tau*(Y+.5*minI(w,1-Y)));
        I Q=D+tau*w;
        I g=pos(w+Y-1);
        I b=rat(-3)-rat(76)*Y;
        I A=rat(45)-rat(191)*V;
        I B=(1-Y)*b;
        I residual=Q-rat(994)*P*T+eta*v-S(Y)-B+w*(-b-rat(76)*(1-Y))
              -6*p*isq(1-V)*(1-Y)*(A-rat(191)*V)+V*(1-2*Y)*A;
        // A finite bound is optional. 0 means no bound yet.
        double hm=tail?0.:r.r;
        auto restrict_h=[&](double u){require(u>0,"nonpositive h bound");hm=hm==0?u:min(hm,u);};
        if(v.l>0)restrict_h((rat(2)*w/v).r);
        if(w.l>0)restrict_h((2*Y/w).r);
        I left=1-2*Y-2*v*x-rat(2)*x*(Y+x);
        if(left.l>0)restrict_h((v*w/left).r);
        if(w.l>0){I beta=left/w; restrict_h((.5*(sqrti(isq(beta)+4*v)-beta)).r);}
        if(w.l>0 && hm>.08 && w.r>0.02){
            double l0=0,u0=hm;
            for(int i=0;i<8;++i) {
                double s=(l0+u0)*.5;
                if((left+w*(I(s)*(1+I(s)/3+isq(s)/12)-v/s)).l>0)u0=s;
                else l0=s;
            }
            hm=u0;
        }
        I u=hm==0?I(0):inv(hm);
        // q'= .15Y, Y/h >= w/2
        residual=residual-rat(150)*maxI(Y*u,.5*w)*isq(g);
        // v L <= a(w/2+Y/3) by positive series, and P^2 < 9.
        I a0=hm==0?residual:residual-pos(.5*Q-rat(80)*hm-rat(9)*w-rat(6)*Y);
        I rho=::ratio(g,w);
        I a1=residual+B*u-rat(75)*isq(Y)*w*isq(u)*unit(1-isq(1-rho));
        if(a0.r<=0&&a1.r<=0){
            if(max(a0.r,a1.r)>worst[tail]){
                worst[tail]=max(a0.r,a1.r);
                record[tail]={r,Y,w,a0,a1};
            }
            ++pass;
            return;
        }
        const double dr=tail?0.:r.width()/max(1.,r.l),dy=Y.width()*2,dw=w.width()/max(.8,w.l);
        require(depth<82 && max({dr,dy,dw})>0,"unresolved small box");
        auto lower=[](I a){return I(a.l,a.mid());};
        auto upper=[](I a){return I(a.mid(),a.r);};
        if(dr>=dy&&dr>=dw){visit(lower(r),Y,w,tail,depth+1);visit(upper(r),Y,w,tail,depth+1);}
        else if(dy>=dw){visit(r,lower(Y),w,tail,depth+1);visit(r,upper(Y),w,tail,depth+1);}
        else {visit(r,Y,lower(w),tail,depth+1);visit(r,Y,upper(w),tail,depth+1);}
    }
};
inline void verify_small(const Price& tab){
    I margin=eta/4;
    for(double c:sc){require(c>=0,"Bernstein coefficient");margin=margin-rat(c)/7;}
    require(margin.l>0.001,"small budget");
    const I tail=expo(-24)*500*(4.5*isq(I(12))+5.5*I(12)+2.75);
    require(tail.r<(I(1)/10000).l,"small tail");
    for(int j=0;j<2400;++j){
        I r=I(j,j+1)/100,v=expi(-r),H=inv(alpha+(1+r)*v);
        require((v*(isq(H)-tau)+2*isq(r*v)*isq(H)*H).r<.639,"derivative");
    }
    Small s{tab};
    auto now=std::chrono::steady_clock::now();
    s.visit(I(0,24),I(0,1),I(0,8),false,0);
    s.visit(I(24),I(0,1),I(0,8),true,0);
    require(s.count==2*(s.pass+s.skip)-2,"small tree count");
    s.report(0);s.report(1);
    cout<<"small "<<s.count<<" passed "<<s.pass<<" skipped "<<s.skip<<" depth "<<s.top<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-now).count()<<endl;
}
