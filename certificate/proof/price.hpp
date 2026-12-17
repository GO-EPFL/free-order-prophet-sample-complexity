#pragma once
#include "interval.hpp"
#include <vector>
constexpr double tau=.375;
const I alpha((I(3414889)/10000000).l,(I(3414891)/10000000).r);
const I Gamma=inv(1+alpha);
// M'(r)>=0. T(r)=exp(r) integral_r^infty exp(-s) M(s) ds.
struct Price {
    static constexpr int K=8192,N=K*24;
    std::vector<I> tab;
    static std::vector<I> make(I c) {
        std::vector<I> g(N+1);
        I x=expo(-1./K);
        I weight=1-x;
        // End interval can be bounded by M(24) and M(+infty).
        auto M=[&](double r){
            I z=expi(I(-r))*(1+r);
            return inv(c+z)-tau*(1-z);
        };
        I b=M(24);
        g[N]=I(b.l,(inv(c)-tau).r);
        for(int j=N-1;j>=0;--j){
            double r=double(j)/K;

            I mid=M(r+.5/K);
            // Use a weighted midpoint Taylor approximation with additive error.
            I dv=expi(I(-r-.5/K));
            I D=(r+.5/K)*dv*(isq(inv(c+(1+r+.5/K)*dv))-tau);
            I err=I(-2.5,2.5)/isq(I(K));
            I summand=weight*(mid+err)+D*((1-x)-x/K-weight*(.5/K));
            g[j]=x*g[j+1]+summand;

        }
        return g;
    }
    Price(){
        require((make(alpha.l)[0]+tau/4).l>1 && (make(alpha.r)[0]+tau/4).r<1,"constant enclosure");
        tab=make(alpha);
    }
    I avg(I r)const{
        require(r.l>=0 && r.r<=24,"table index");
        int l=std::clamp(int(std::floor(K*r.l)),0,N);
        int u=std::clamp(int(std::ceil(K*r.r)),0,N);
        return I(tab[l].l,tab[u].r);
    }
};
