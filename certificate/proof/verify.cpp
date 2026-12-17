// Free-order prophet inequality. C++20, strict binary64. See README.
#include "boxes.hpp"
#include "small.hpp"
#include <atomic>
#include <thread>
#include <memory>
#include <mutex>
std::mutex report_lock;

struct Tree {
    const Cert& cf;
    const Price& prices;
    long long count=0,passed=0,empty=0;
    int top=0;
    double maximum=-1.e30;
    long long requiring_refinement=0;
    Box worst{};
    void diagnostic(int part)const{
        auto copy=worst;
        State st;
        bool need=false;
        Details d;
        require(copy.state(st),"inconsistent diagnostic bound");
        auto [u,v]=st.eval(prices,cf,need,&d);
        auto higher=[](const std::array<I,2>& z){return max(z[0].r,z[1].r);};
        require(max(u.r,v.r)==maximum&&min(higher(d.direct),higher(d.lag))==u.r
            &&(d.tried?min(higher(d.basic),higher(d.affine)):higher(d.basic))==v.r
            &&(need==(higher(d.basic)>0)),"inconsistent diagnostic residual");
        std::cout<<"  leaf "<<cf.lo<<" "<<part<<" "<<std::hexfloat;
        for(I x:worst.z)std::cout<<x.l<<" "<<x.r<<" ";
        std::cout<<"sigma "<<d.survival.l<<" "<<d.survival.r
                 <<" upper "<<u.r<<" "<<v.r<<" active "<<int(v.r>u.r)
                 <<" needed "<<int(need);
        auto pair=[](const char* name,const std::array<I,2>& z){
            std::cout<<" "<<name<<" "<<z[0].r<<" "<<z[1].r;
        };
        pair("direct",d.direct);pair("lag",d.lag);pair("basic",d.basic);
        if(d.tried)pair("affine",d.affine);
        std::cout<<std::defaultfloat<<std::endl;
    }

    void visit(Box box,int depth) {
        require(++count<=50000000 && depth<=96,"unresolved box");
        top=max(top,depth);
        State state;
        const Box original=box;
        if(!box.state(state)){++empty;return;}
        bool need;
        auto [r0,r1]=state.eval(prices,cf,need);
        require(!r0.empty()&&!r1.empty(),"empty estimate");
        if(r0.r<=0&&r1.r<=0){
            ++passed;
            requiring_refinement+=int(need);
            if(max(r0.r,r1.r)>maximum){
                maximum=max(r0.r,r1.r);
                worst=original;
            }
            return;
        }

        // Splitting is heuristic only. Both closed children must be certified.
        auto [r,a,L,y]=box.z;
        double widths[]={r.width(),a.width()/a.l*min(1.,L.r*a.r+.03),
                         L.width()/max(.8,L.r),box.pre?y.width():0.};
        int j=int(std::max_element(widths,widths+4)-widths);
        double m=box.z[j].mid();
        require(box.z[j].l<m && m<box.z[j].r,"split stagnated");
        Box right=box;
        box.z[j].r=m;
        right.z[j].l=m;
        visit(box,depth+1);
        visit(right,depth+1);
    }
    void prove(int part){
        auto now=std::chrono::steady_clock::now();
        const I a=cf.range,r(0,24);
        const double Lmax=(24/I(a.l)).r,Wmax=inv(sqrti(I(a.l))).r;
        if(part==0)visit({{r,a,I(0,1),I(0,1)},true,true},0);
        if(part==1)visit({{r,a,I(1,Lmax),I(0,1)},false,true},0);
        if(part==2)visit({{r,a,I(1,Lmax),I(1,Wmax)},false,false},0);
        require(count==2*(passed+empty)-1,"tree count");
        require(passed>0,"no retained boxes");
        std::lock_guard<std::mutex> lock(report_lock);
        diagnostic(part);
        double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-now).count();
        std::cout<<"  part "<<part<<" nodes "<<count<<" passed "<<passed<<" empty "<<empty
                 <<" depth "<<top<<" max "<<maximum<<" refined "<<requiring_refinement<<" seconds "<<elapsed<<std::endl;
    }
};
int main(int argc,char**){
    try{
        require(argc==1,"run from the directory containing data/ without arguments");
        check_platform();
        const Price prices;
        std::cout<<"constant bracket and weighted integrals checked"<<std::endl;
        verify_small(prices);
        int edge=2;
        std::vector<std::unique_ptr<Cert>> certs;
        long long count=0;
        for(int i=0;i<15;++i){
            const std::string path=std::string("data/s")+(i<10?"0":"")+std::to_string(i)+".txt";
            certs.emplace_back(std::make_unique<Cert>(path));
            const Cert& c=*certs.back();
            require(c.lo==edge,"gap between slabs");
            edge=c.hi;
            std::cout<<"slab "<<i<<" ["<<c.lo<<","<<c.hi<<"]/1000 net allowance "<<c.allowance<<std::endl;
        }
        require(edge==1000,"incomplete cover");
        std::atomic<int> task{0};
        std::array<long long,45> nodes{};
        auto driver=[&](){
            for (;;) {
                int job=task.fetch_add(1);
                if(job>=45) return;
                int i=job%15;
                int part=std::array<int,3>{1,0,2}[job/15];
                Tree tree{*certs[i],prices};
                tree.prove(part);
                nodes[3*i+part]=tree.count;
            }
        };
        std::vector<std::thread> workers;
        for(int i=0;i<6;i++) workers.emplace_back(driver);
        for(auto& job:workers) job.join();
        for(auto n:nodes){ require(n>0,"incomplete root"); count+=n; }
        std::cout<<"PASS small and 15 slabs; "<<count<<" nodes in the slabs"<<std::endl;
        return 0;
    } catch(const std::exception& e){
        std::cerr<<"FAIL: "<<e.what()<<std::endl;
        return 1;
    }
}
