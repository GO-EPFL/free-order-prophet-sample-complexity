#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cfloat>
#ifdef __FAST_MATH__
#error "Fast math is not supported."
#endif
// Individual unsafe options are refused as well: finite-math-only would make the
// isfinite guards unreliable, and contraction into fused multiply-add would
// change the rounding that the outward widening assumes.
#if defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__
#error "Finite-math-only is not supported."
#endif
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif
#include <cmath>
#include <cstdint>
#include <limits>
#include <cstdio>
#include <cstdlib>
#include <cfenv>
#include <stdexcept>

using std::max;
using std::min;
using std::abs;
inline void require(bool value,const char* msg) { if (!value) throw std::runtime_error(msg); }
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
static_assert(sizeof(double)==8);
static_assert(FLT_EVAL_METHOD==0);
using bits=std::uint64_t;
inline void check_platform() {
    require(std::fegetround()==FE_TONEAREST,"use round to nearest");
    require(std::bit_cast<bits>(1.)==0x3ff0000000000000ULL &&
            std::bit_cast<bits>(-1.)==0xbff0000000000000ULL,"unsupported double format");
    volatile double v=std::numeric_limits<double>::denorm_min();
    require(v>0 && v+v==std::bit_cast<double>(bits(2)),"gradual underflow required");
}
inline double up(double x) {
    require(std::isfinite(x),"nonfinite operation");
    if (x==0) return std::numeric_limits<double>::denorm_min();
    return std::bit_cast<double>(std::bit_cast<bits>(x)+(x>0?1:-1));
}
inline double dn(double x) {return -up(-x);}
struct I{
    double l,r;
    I():l(0),r(0){}
    I(double x):l(x),r(x){require(std::isfinite(x),"bad point");}
    I(double a,double b):l(a),r(b){require(std::isfinite(a)&&std::isfinite(b),"bad interval");}
    bool empty() const{return l>r;}
    double width() const{return r-l;}
    double mid() const{return (r+l)*.5;}
    double mag() const{return max(abs(l),abs(r));}
};
inline I operator-(I x){return {-x.r,-x.l};}
inline I operator+(I x,I y){return {dn(x.l+y.l),up(x.r+y.r)};}
inline I operator-(I x,I y){return {dn(x.l-y.r),up(x.r-y.l)};}
inline I operator*(I x,I y){
    double a=x.l*y.l,b=x.l*y.r,c=x.r*y.l,d=x.r*y.r;
    return {dn(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d)))};
}
inline I operator*(double x,I y){ return x>=0?I{dn(x*y.l),up(x*y.r)}:I{dn(x*y.r),up(x*y.l)}; }
inline I operator*(I y,double x){ return x*y; }
inline I inv(I x){require(x.l>0,"nonpositive denominator");return {dn(1/x.r),up(1/x.l)};}
inline I operator/(I x,I y){return x*inv(y);}
inline I isq(I x){return {x.l*x.r<=0?0:dn(min(x.l*x.l,x.r*x.r)),up(max(x.l*x.l,x.r*x.r))};}
inline I cap(I a,I b){return {max(a.l,b.l),min(a.r,b.r)};}
inline I maxI(I a,I b){return {max(a.l,b.l),max(a.r,b.r)};}
inline I minI(I a,I b){return {min(a.l,b.l),min(a.r,b.r)};}
inline I pos(I x){return {max(0.,x.l),max(0.,x.r)};}
inline I unit(I x){return minI(1,pos(x));}
inline I sqrti(I x){require(x.r>=0,"sqrt negative");return {x.l<=0?0:dn(std::sqrt(x.l)),up(std::sqrt(x.r))};}
inline I ratio(I a,I b){return b.l<=0?I{0,1}:unit(a/b);}
inline I relfrac(I x) {require(x.l>=0,"fraction");return {dn(x.l/up(1+x.l)),up(x.r/dn(1+x.r))};} // x>=0
// For |x|<=32, exp(x)=exp(x/128)^128. Bound the tail after degree 12 by 2*(1/4)^13/13! < 2^-57.
inline I expo(double x) {
    require(abs(x)<=32,"exp range");
    I y=I(x)*0x1p-7;
    I b=1;
    for (int j=12;j>0;--j)b=1+y*(b/j);
    b=b+I(-0x1p-57,0x1p-57);
    for(int j=0;j<7;++j)b=isq(b);
    return b;
}
inline I expi(I x){return {expo(x.l).l,expo(x.r).r};}
inline I log_series(double m) {
    require(1<=m && m<=2,"bad mantissa");
    I u=(I(m)-1)/(I(m)+1),q=isq(u);
    I b=0;
    for(int j=31;j>0;j-=2)b=inv(I(j))+q*b;
    // series for log m, u<=1/3, remaining tail < 2^-55
    return 2*u*b+I(0,0x1p-55);
}
inline I logpos(double x) {
    require(x>0,"log range");
    int e;
    double m=std::frexp(x,&e)*2;
    static const I ln2=log_series(2.);
    return log_series(m)+(e-1)*ln2;
}
inline I logi(I x){return {logpos(x.l).l,logpos(x.r).r};}
inline I phis(double h){
    require(h>=0,"phi argument");
    // (exp h - 1 - h)/h^2
    if(h>.1)return (expo(h)-1-h)/isq(h);
    I b=inv(12.);
    for(int k=11;k>=2;--k) b=(1+h*b)/k;
    return b+I(0,0x1p-54);
}
inline I phi(I h){return {phis(h.l).l,phis(h.r).r};}
inline I psi1(double z){
    require(z>=0,"psi argument");
    if(z<1.e-6)return I(0,z);
    I a=1+I(z);
    return (a*logi(a)-z)/z;
}
inline I psi(I x){return {max(0.,psi1(x.l).l),min(x.r,psi1(x.r).r)};}
inline I simone(double h){
    if (h<1.e-6) return I(dn(1-h),1);
    return (1-expo(-h))/h;
}
inline I sint(I h) {return {simone(h.r).l,simone(h.l).r};}
inline I thone(double h){
    if(h<1.e-6)return I(dn(.5-h),.5);
    return simone(h)/(1+expo(-h));
}
inline I tht(I h){return {thone(h.r).l,thone(h.l).r};}
inline I phid1(double h){
    // derivative of phi. Monotone for h>=0.
    if(h<=.1){

        // phi'=sum_{k>=0} (k+1)*h^k/(k+3)!
        I b=11;
        for(int k=9;k>=0;--k)b=(k+1)+h*b/(k+4);
        return b/6+I(0,0x1p-52);
    }
    return (expo(h)-1-2*h*phis(h))/isq(h);
}
inline I phid(I h){return {phid1(h.l).l,phid1(h.r).r};}
