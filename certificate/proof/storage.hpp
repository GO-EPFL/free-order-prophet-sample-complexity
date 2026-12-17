#pragma once
#include "price.hpp"
#include <fstream>
#include <string>
// Affine interval for polynomial calculations. e bounds the residual, w bounds |linear|+e.
struct A{
    double c,g[4],e,w;
    A(double x=0):c(x),g{},e(0),w(0){}
    A(I x,int i):A(x.mid()){g[i]=w=up(max(c-x.l,x.r-c));}
    double l1()const{return up(up(abs(g[0])+abs(g[1]))+up(abs(g[2])+abs(g[3])));}
    I box()const{return I(dn(c-w),up(c+w));}
    double mag()const{return up(abs(c)+w);}
};
// One rounded sum or product costs at most 2^-52 times the exact
// absolute result plus one least subnormal. For each operation below,
// summing over the centre and four linear coefficients costs at most
// 2^-48*(1+scale), including the products inside two-term dot products.
// All nonnegative bounds are accumulated upwards.
constexpr double eps=0x1p-48;
inline void finish(A& a,double error,double scale){
    const double pad=up(eps*up(1+scale));
    a.e=up(error+pad);
    a.w=up(a.l1()+a.e);
    require(std::isfinite(a.c)&&std::isfinite(a.w),"nonfinite affine value");
}
inline A operator-(A x){
    x.c=-x.c;for(double& v:x.g)v=-v;
    return x;
}
inline A operator+(const A& x,const A& y) {
    A a(x.c+y.c);
    for(int i=0;i<4;++i)a.g[i]=x.g[i]+y.g[i];
    finish(a,up(x.e+y.e),up(x.mag()+y.mag()));
    return a;
}
inline A operator-(const A& x,const A& y){return x+(-y);}
inline A operator*(const A& x,const A& y) {
    A a(x.c*y.c);
    for(int i=0;i<4;++i)a.g[i]=x.c*y.g[i]+x.g[i]*y.c;
    double err=up(up(x.w*y.w)+up(up(abs(x.c)*y.e)+up(x.e*abs(y.c))));
    finish(a,err,up(x.mag()*y.mag()));
    return a;
}
inline A operator*(double x,const A& y) {
    A a(x*y.c);
    for(int i=0;i<4;++i)a.g[i]=x*y.g[i];
    finish(a,up(abs(x)*y.e),up(abs(x)*y.mag()));
    return a;
}
inline A operator*(const A& x,double y){return y*x;}
inline A operator-(double x,const A& y){return A(x)+(-y);}
inline A operator-(const A& x,double y){return x+A(-y);}
inline A operator+(const A& x,double y){return x+A(y);}
inline A operator+(double x,const A& y){return y+x;}

inline A ball(I r) {
    A a(r.mid());
    a.w=a.e=up(max(a.c-r.l,r.r-a.c));return a;
}
inline A approx(const A& x,I fun_at_c,I derivative){
    const A m=ball(derivative);
    return ball(fun_at_c)+(x-x.c)*m;
}
inline A inverse(const A& x,I hull){
    if(x.c<=0||x.w>=.45*x.c)return ball(inv(hull));
    hull=I(min(x.c,hull.l),max(x.c,hull.r));
    return approx(x,inv(I(x.c)),-isq(inv(hull)));
}
inline A powfrac(const A& x,I hull) {
    if(x.c<0||x.w>=.45*(1+x.c))return ball(relfrac(hull));
    hull=I(min(x.c,hull.l),max(x.c,hull.r));
    return approx(x,relfrac(I(x.c)),isq(inv(1+hull)));
}
inline A narrow(const A& x,I hull){
    if(x.w>1.25*hull.width())return ball(hull);
    return x;
}
inline A positive(const A& x){
    if(x.c>=x.w)return x;
    if(x.c<=-x.w)return A(0);
    return ball(pos(x.box()));
}
inline A smaller(const A& x,const A& y){
    if(x.box().r<y.box().l)return x;
    if(y.box().r<x.box().l)return y;
    return ball(minI(x.box(),y.box()));
}
struct At {
    A v,h,w,p,Y,L,a,r;
};
struct Term {int i,j,k,l;double a;};
struct Cert{
    I range;
    double eta,S[7],q[4];
    std::vector<Term> B,C,tailB,tailC;
    double allowance;
    int lo,hi;
    Cert(const std::string& path){
        std::ifstream f(path);
        f>>lo>>hi;
        require(f && 2<=lo && lo<hi && hi<=1000,"invalid endpoints");
        range=I((I(lo)/1000).l,min(1.,(I(hi)/1000).r));
        auto dyadic=[&](){
            long long k=0;
            f>>k;
            require(f && -(1LL<<36)<=k && k<=(1LL<<36),"invalid coefficient");
            return double(k)*0x1p-27;
        };
        eta=dyadic();
        require(f && range.l>0 && range.l<=range.r && range.r<=1 && eta>=0 && eta<10,"certificate range");
        I budget=I(eta)*.25;
        for(double& a:S){a=dyadic();require(f && a>=0 && a<10,"S");budget=budget-I(a)/7;}
        I bsum=0,csum=0,qsum=0;
        for(double& a:q){a=dyadic();require(f&&a>=0&&a<1,"q");qsum=qsum+a;}
        int n=0;f>>n;require(f&&n>=0&&n<=256,"B length");
        for(int i=0;i<n;++i){
            Term t{};f>>t.i>>t.j>>t.k>>t.l;t.a=dyadic();
            require(f&&t.i>=0&&t.j>=0&&t.k>=0&&t.l>=0&&max({t.i,t.j,t.k,t.l})<=5&&abs(t.a)<=200,"B");
            B.push_back(t);bsum=bsum+abs(t.a);
        }
        f>>n;require(f&&n>=0&&n<=128,"A length");
        for(int i=0;i<n;++i){
            Term t{};f>>t.i>>t.j;t.a=dyadic();
            require(f&&t.i>=0&&t.j>=0&&max(t.i,t.j)<=5&&abs(t.a)<=200,"A");
            C.push_back(t);csum=csum+abs(t.a);
        }
        f>>std::ws;
        require(f.eof(),"trailing tokens");
        I a=range.l;
        const I v=expo(-24);
        I loss=24*v/a*bsum+6*v*csum+qsum*24*isq(v/a)+(9+tau/a)*isq(v)/a*301;
        allowance=(budget-loss).l;
        require(allowance>inv(I(2000)).r,"insufficient tail allowance");
        // At Y=1 combine equal powers. Sums are exact: at most 256
        // signed integers with absolute value at most 2^36 in units 2^-27.
        auto compress=[](const std::vector<Term>& src){
            std::vector<Term> dst;
            for(Term t:src){
                require(std::floor(t.a*0x1p27)==t.a*0x1p27,"coefficient lattice");
                bool found=false;
                for(auto& p:dst){
                    if(p.i==t.i && p.k==t.k && p.l==t.l){
                        p.a+=t.a; found=true;break;
                    }
                }
                if(!found){t.j=0;dst.push_back(t);}
            }
            return dst;
        };
        tailB=compress(B);tailC=compress(C);
    }
    std::array<A,2> stor(const At& t,I v,I y,I w,I h,I a,bool pre)const{
        // Here F, H, L stand for the bounded coordinates X, u, l respectively.
        A F=powfrac(6*t.v,6*v),Y=t.Y,H=powfrac(t.h,h),L=powfrac(t.w,w);
        A ff[7],yy[7],hh[7],ll[7],ey[7];
        ff[0]=yy[0]=hh[0]=ll[0]=ey[0]=1.;
        for(int i=1;i<=6;++i){
            ff[i]=ff[i-1]*F;yy[i]=yy[i-1]*Y;
            hh[i]=hh[i-1]*H;ll[i]=ll[i-1]*L;ey[i]=ey[i-1]*(1-Y);
        }
        A B,fi,li,ki,by,aa,ay,ss;
        for(Term t:(pre?this->B:tailB)){
            A b=t.a*(ff[t.i]*hh[t.k]*ll[t.l]);
            A s=b*yy[t.j];
            B=B+s;
            if(t.i)fi=fi+double(t.i)*s;
            if(t.l)li=li+double(t.l)*s;
            if(t.k)ki=ki+double(t.k)*s;
            if(t.j && pre)by=by+double(t.j)*b*yy[t.j-1];
        }
        for(Term t:(pre?this->C:tailC)){
            A s=t.a*ff[t.i]*yy[t.j];
            aa=aa+double(t.i+1)*s;
            if(pre)ay=ay+double(t.j+1)*s;
        }
        if(pre){
            double bn[7]={1,6,15,20,15,6,1};
            for(int i=0;i<=6;++i)ss=ss+bn[i]*(S[i]*(yy[i]*ey[6-i]));
        }
        // fi,li,ki are the partial derivatives times their own variable;
        // aa=A+V A_V, ay=A+Y A_Y. Return D0-C S and D1.
        A base=B+(1-L)*li;
        A c0=-base-(1-F)*fi+F*ay-ss;
        A c1=base+(1-H)*ki;
        A cf=-6.*(1-F)*(1-F)*aa;
        A b0=c0+t.p*cf;
        A b1=c1;
        I rho=1;
        I qq=I(q[0])+y*(q[1]+y*(q[2]+y*q[3]));
        if(pre){
            b0=b0+t.w*by;
            I qd=I(q[1])+y*(2*I(q[2])+y*(3*I(q[3])));
            I gap=pos(y+w-1);
            rho=ratio(gap,w);
            if(gap.r<=0)rho=0.;
            b0=b0-ball(qd*gap*rho*(v/a));
        }else b0=b0+2*ball(qq)*t.v*inverse(t.a,a);
        if (!pre || (rho.l>0 && w.l>0 && h.l>0)){
            A qqa=q[0]+Y*(q[1]+Y*(q[2]+Y*q[3]));
            A ra=pre?(1-Y)*inverse(t.w,w):A(0.);
            A va=t.v*inverse(t.a,a);
            b1=b1-qqa*va*(1-ra*ra);
        }else b1=b1-ball(qq*(v/a)*unit(1-isq(1-rho)));
        return {b0,b1};
    }
};
