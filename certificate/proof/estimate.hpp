#pragma once
#include "storage.hpp"
inline I F0p(double r){return unit(1-(1+I(r))*expo(-r));}
inline I F0(I r){return {F0p(r.l).l,F0p(r.r).r};}
inline I Mint(I F){return inv(1+alpha-F)-tau*F;}
inline I Minc(I F){return {Mint(F.l).l,Mint(F.r).r};}
// One-sided contract. The LEFT endpoint bounds J from below. The right
// endpoint need only enclose this conservative formula, not the full J.
inline I justlow(I d,I R,I Fz,I z,I w,I v,I r,I F,I H){
    I left=pos(Fz-d);
    if(left.l>0 && d.l>0){
        I f=I(d.l)/(I(R.r)*(1-I(z.l)));
        I sum=0;
        for(int i=0;i<5;++i){
            I lo=I(i)/5,hi=I(i+1)/5;
            I ui=I(d.l)+lo*I(left.l);
            I m=(isq(inv(1+alpha-ui))-tau)*f;
            I s=minI(hi,maxI(lo,m/(tau+m)));
            sum=sum+tau*(isq(s)-isq(lo))+m*(isq(1-s)-isq(1-hi));
        }
        return pos(.5*isq(I(left.l))*sum);
    }
    I rt=pos(minI(1,d)-F);
    if(rt.l>0){
        I b=(isq(I(H.l))-tau)*I(w.l)/(I(v.r)*(1+I(r.r)));
        return pos(.5*tau*isq(I(rt.l))*b/(tau+b));
    }
    return 0;
}
struct Details {
    I survival;
    std::array<I,2> direct,lag,basic,affine;
    bool tried=false;
};
struct State{
    // L=k=h/a, p=e=vY/w, hh=j(h)/h, in the notation of Appendix C.
    I r,v,a,L,h,w,Y,W,p,R,z,F,Fz,H,d,hh;
    bool pre;
    bool shortL;
    At vars() const {
        A Ra(r,0),aa(a,1),l(L,2),Ya=pre?A(Y,3):A(1.),pa=p.l,ha=narrow(aa*l,h);
        if(shortL){
            pa=A(p,3);
            Ya=narrow(l*pa,Y);
        }else{
            pa=narrow(Ya*inverse(l,L),p);
        }
        A va=approx(Ra,expo(-Ra.c),-v);
        A wa=narrow(va*l,w);
        return At{va,ha,wa,pa,Ya,l,aa,Ra};
    }
    // An affine enclosure for the lower saving used in R1. On any
    // unresolved branch use the scalar lower estimate, never an upper
    // bound on the saving. The only comparison is on residual uppers.
    A Jref(const At& x,const A& Pa,const A& Fa,const A& Ha,const A& ph,I jsave)const{
        A Wa=x.Y;
        A da=Wa-x.w*x.h*ph;
        A Ra=x.r-x.h;
        if(Ra.c<0 || Ra.c>=25 || x.h.c<=0 || x.h.c>=25 || h.l<=1.e-7)return ball(jsave);
        I extR(min(R.l,Ra.c),max(R.r,Ra.c));
        I extz=expi(-extR);
        A Fza=approx(Ra,F0p(Ra.c),extR*extz);
        A J;
        if(d.r<Fz.l && d.l>0 && R.l>0){
            A diff=Fza-da;
            A za=approx(Ra,expo(-Ra.c),-extz);
            A f=da*inverse(Ra*(1-za),R*(1-z));
            A S;
            for(int i=0;i<5;++i){
                I il=I(i)/5,ih=I(i+1)/5;
                A u=da+ball(il)*diff;

                // interval evaluation using (1-il)d + il Fz
                I ui=(1-il)*d+il*Fz;
                A T=inverse(1+ball(alpha)-u,1+alpha-ui);
                A B=(T*T-tau)*f;
                I b=B.box();
                if(b.l<=0 || b.r>100)return ball(jsave);
                auto sw=[&](double a){return minI(ih,maxI(il,I(a)/(I(tau)+a)));};
                auto slope=[&](double a){return isq(1-sw(a))-isq(1-ih);};
                I s0=sw(B.c);
                I slopeI(slope(b.r).l,slope(b.l).r);
                I ci=tau*(isq(s0)-isq(il))+B.c*slope(B.c);
                S=S+approx(B,ci,slopeI);
            }
            J=.5*diff*diff*S;
        }else if(d.l>F.r && d.r<1){
            A b=(Ha*Ha-tau)*x.w*inverse(x.v*(1+x.r),v*(1+r));
            if(b.box().l<=0)return ball(jsave);
            J=.5*tau*(da-Fa)*(da-Fa)*b*inverse(tau+b,tau+b.box());
        }else return ball(jsave);
        A arg=x.h+x.a*da*Pa;
        I di=arg.box();
        if(di.r>30||di.l<0)return ball(jsave);
        A ee=approx(arg,expo(-arg.c),-expi(-di));
        // This local p is the qualifying probability 1-exp(-h).
        A p=approx(x.h,1-expo(-x.h.c),expi(-I(min(h.l,x.h.c),max(h.r,x.h.c))));
        I px=1-expi(-h);
        A result=x.a*inverse(x.v,v)*ee*J*inverse(p*p,isq(px));
        if(result.box().r>5)return ball(jsave);
        return result;
    }
    // Only upper endpoints are used: the savings may be *lower*
    // bounds, and we may take the smaller of two valid upper bounds.
    std::array<I,2> eval(const Price& pr,const Cert& cf, bool& needed, Details* info=nullptr)const{
        needed=false;
        auto x=vars();
        auto storage=cf.stor(x,v,Y,w,h,a,pre);
        I M=Minc(F);
        I P=M+tau*Y;
        I TM=pr.avg(r);
        A Fa=approx(x.r,F0p(x.r.c),r*v);
        A Ha=inverse(1+ball(alpha)-Fa,1+alpha-F);
        A Ma=Ha-tau*Fa;
        A Pa=Ma+tau*x.Y;
        A psq=Pa*Pa;
        A Da=x.r*x.v*(Ha*Ha-tau);
        A TMa=approx(x.r,expo(-x.r.c)*pr.avg(x.r.c),-(v*M));
        A add;
        if(!pre)add=1.;
        else if(up(Y.r+w.r)<=1)add=x.Y+.5*x.w;
        else if(dn(Y.l+w.l)>=1 && w.l>0)add=1-.5*(1-x.Y)*(1-x.Y)*inverse(x.w,w);
        else {
            auto inc=[](double y,double w){
                if(w==0||up(y+w)<=1)return I(y)+(I(w)*.5);
                if(dn(y+w)>=1)return 1-isq(1-I(y))/(2*I(w));
                // use a wide but safe bound when the branch is uncertain
                return I(y,1);
            };
            add=ball(I(inc(Y.l,w.l).l,inc(Y.r,w.r).r));
        }
        A Ta=TMa+tau*x.v*add;
        A Qa=positive(Da+(pre?tau*x.w:A(0.))-psq*x.v*x.h);
        A Za=Qa-Pa*Ta;
        // Bound survival by the past mean of M and its current value.
        I ip=pre?.5*isq(Y):W-.5;
        I sl=cap(expneg((M*W+tau*ip)*a),I(0,1));
        I bar=Gamma;
        if(r.l>0 && v.r<1)bar=maxI(Gamma,(1-I(.25*tau)-v*TM)/(1-v));
        I sh=expneg(a*(I(bar.l)*W+tau*ip));
        I ss(sl.l,min(1.,sh.r));
        require(!ss.empty(),"survival reversed");
        A loss=pre?A(0):tau*x.v*inverse(x.a,a);
        // For W>=1 use 1-w L instead of d, and a d <= sqrt(a).
        I js;
        if(pre)js=justlow(d,R,Fz,z,w,v,r,F,H);
        else {
            I rt=pos(1-F-w*hh);
            I k=(isq(I(H.l))-tau)*I(w.l)/(I(v.r)*(1+I(r.r)));
            js=pos(.5*tau*isq(I(rt.l))*k/(tau+k));
        }
        I save(0);
        if(js.l>0 && h.r>0){
            I price=I(h.r)+(pre?I(a.r)*I(d.r):sqrti(a))*I(P.r);
            I pmax=1-expo(-h.r);
            save=minI(5,(I(a.l)/I(v.r))*expneg(price)*js/isq(pmax));
        }
        A base=storage[0]+cf.eta*x.v-loss;
        if(info)info->survival=ss;
        auto wsum=[&](A b,A z,std::array<I,2>* out){
            auto x1=(b+ss.l*z).box(),x2=(b+ss.r*z).box();
            if(out)*out={x1,x2};
            return I(min(x1.l,x2.l),max(x1.r,x2.r));
        };
        I R1=wsum(x.h*base+storage[1],x.h*Za,info?&info->basic:nullptr)-save;
        if(info) for(auto& z:info->basic)z=z-save;
        I s=pos(r-logi(1+hh));

        A ph=(x.h.c>=0 && x.h.c<=25)?approx(x.h,phis(x.h.c),phid(I(min(h.l,x.h.c),max(h.r,x.h.c)))):ball(phi(h));
        if(pre && js.l>0 && R1.r>0 && r.width()<.12 && h.l>.005){
            auto refined=Jref(x,Pa,Fa,Ha,ph,save);
            if(info)info->tried=true;
            R1=minI(R1,wsum(x.h*base+storage[1]-refined,x.h*Za,info?&info->affine:nullptr));
            needed=R1.r<=0;
        }
        // Delta from the earlier rank s. At W>=1 omit the extra gain.
        A lshift=narrow(x.h*ph,hh);
        A ps=ball(psi(hh));
        if(lshift.c>0 && lshift.c<=hh.r && lshift.c>=hh.l)ps=narrow(approx(lshift,psi1(lshift.c),I((.5/(1+hh)).l,.5)),psi(hh));
        A minus_psi=x.r-ps;
        A Hsa=inverse(1+ball(alpha)-Fa+x.v*lshift*minus_psi,1+alpha-F0(s));
        A dm=(Ha*Hsa-tau)*x.v*ph*minus_psi;
        A extra=pre?tau*x.w*ph:A(0.);
        A ga=dm+extra-psq*x.v*lshift;
        I R0=minI(wsum(base,Za,info?&info->direct:nullptr),
                  wsum(base,Za-ga,info?&info->lag:nullptr));
        return {R0,R1};
    }
    static I expneg(I x){
        // For nonnegative budget known at most 3, except price in Jensen.
        if(x.r>32)return I(0,1);
        return expi(-pos(x));
    }
};
