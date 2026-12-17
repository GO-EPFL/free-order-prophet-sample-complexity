#pragma once
#include "estimate.hpp"
struct Box {
    std::array<I,4> z; // r, a, k=h/a, W (or e=W/k for part 0)
    // In State, L means k, p means e and hh means the paper's L=j(h)/h.
    bool shortL,pre;
    bool state(State& s) {
        auto& [r,a,L,b]=z;
        if(a.l<=0||r.l<0||L.l<0)throw std::runtime_error("domain");
        s.pre=pre;s.shortL=shortL;
        s.v=unit(expi(-r));s.r=r;
        s.F=F0(r);s.H=inv(1+alpha-s.F);
        // Tighten h and L from endpoint moment.
        I maxh=.5*logi(1+a/isq(s.v));
        I minh=-.5*logi(minI(1,pos(1-a)+isq(s.v)));
        I hr(max(0.,minh.l),min(r.r,maxh.r));
        if(hr.empty())return false;
        L=cap(L,hr/a);
        if(L.empty())return false;
        s.h=cap(hr,L*a);
        if(s.h.empty())return false;
        s.a=a;s.L=L;
        s.w=pos(s.v*L);
        s.R=pos(r-s.h);s.Fz=F0(s.R);
        s.z=unit(expi(-s.R));
        s.hh=pos(s.h*phi(s.h));
        I dmin(0);
        if(a.l>isq(s.z).r){
            dmin=(a-isq(s.z))/(a*(1+s.z)*(1+sqrti((1-a)/(1-isq(s.z)))));
        }
        I Wmin=pos(dmin+s.w*s.hh);
        I plim=pos(sint(s.h)-s.v);
        I Wmax=minI(plim*L, pos(sqrti(L*tht(s.h))-s.w));
        // Necessary moment bounds only. Discard a box solely when
        // these intersections prove it contains no reachable state.
        I domain(Wmin.l,Wmax.r);
        if(domain.empty())return false;
        if(shortL){
            b=cap(b,I(max(0.,(s.v*s.hh).l),min(1.,plim.r)));
            if(L.l>0)b=cap(b,domain/L);
            if(b.empty())return false;
            s.p=b;
            s.W=cap(cap(domain,I(0,1)),b*L);
        }else{
            b=cap(b,domain);
            if(b.empty())return false;
            s.W=b;
            s.p=cap(I(0,plim.r),minI(1,b)/L);
        }
        if(s.W.empty()||s.p.empty())return false;
        s.Y=pre?s.W:I(1);
        s.d=cap(I(dmin.l,s.W.r),s.W-s.w*s.hh);
        if(s.d.empty())return false;
        return true;
    }
};
