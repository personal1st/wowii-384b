#include "../graphs/triangle_search.hpp"
#include <numeric>
#include <random>
using Domain=std::vector<Mask>;
using Domains=std::array<Domain,7>;
#include "m19_mask_support.hpp"

static int check_matching(std::mt19937& rng,int maximum) {
    int labels=maximum-1,rows=maximum==19 ? 15 : labels;
    const int full_set=(1<<rows)-1, inf=mask_support::infinity;
    int tests=0;
    for(int trial=0;trial<48;++trial) {
        mask_support::Costs cost;
        for(auto& row:cost) row.fill(inf);
        for(int i=1;i<=rows;++i) for(int t=1;t<=labels;++t)
            if((trial%2==0 && i==t) || int(rng()%100)<10+trial%5*15)
                cost[i][t]=rng()%55;
        std::vector<int> dp(full_set+1,inf);
        dp[0]=0;
        for(int t=1;t<=labels;++t) for(int mask=full_set-1;mask>=0;--mask) if(dp[mask]<inf) {
            for(Mask remaining=full_set^mask;remaining;remaining&=remaining-1) {
                int i=first(remaining);
                dp[mask|bit(i)]=std::min(dp[mask|bit(i)],dp[mask]+cost[1+i][t]);
            }
        }
        int best=dp[full_set];
        for(int allowance:{53,145,std::min(950,best-1),std::min(951,best),std::min(952,best+1)}) {
            mask_support::RowPrices u{};
            std::array<int,mask_support::max_label+1> v{};
            int slack;
            bool ok=mask_support::matching(cost,labels,allowance,u,v,slack,rows);
            if(ok!=(best<=allowance)) throw std::logic_error("matching differs from subset DP");
            if(ok) {
                int dual=std::accumulate(u.begin()+1,u.end(),0)+std::accumulate(v.begin()+1,v.begin()+labels+1,0);
                if(dual!=best || slack!=allowance-dual) throw std::logic_error("incorrect dual sum");
                for(int t=1;t<=labels;++t) for(int i=1;i<=rows;++i)
                    if(v[t]>0 || u[i]+v[t]>cost[i][t]) throw std::logic_error("invalid dual price");
            }
            ++tests;
        }
    }
    return tests;
}

int main(int argc,char** argv) {
    if(argc!=10) return 2;
    Graph j=decode(argv[1]),w=decode(argv[2]),base=j;
    base.append(255);
    int maximum=base.triangles[8];
    std::array<Mask,7> target;
    for(int x=0;x<7;++x) target[x]=std::stoi(argv[x+3]);
    std::array<int,256> edges{};
    for(Mask a=0;a<256;++a) for(int i=0;i<8;++i) for(int h=0;h<i;++h)
        edges[a]+=(a&bit(i)) && (a&bit(h)) && (j.row[i]&bit(h));
    std::mt19937 rng(38419);
    int positives=0,partials=0;
    for(int x=0;x<7;++x) for(Mask a=0;a<256;++a) {
        Domains dom;
        Graph g=base;
        for(int y=0;y<7;++y) {
            Mask b=y==x?a:target[y];
            dom[y]={b};
            g.append(b|((w.row[y]&full(y))<<9));
        }
        Mask counts=0;
        bool distinct=true;
        for(int v=0;v<16;++v) {
            int count=0;
            for(int u=0;u<16;++u) for(int z=0;z<u;++z)
                count+=(g.row[v]&bit(u)) && (g.row[v]&bit(z)) && (g.row[u]&bit(z));
            if(count<1 || count>maximum) distinct=false;
            else {
                if(counts&bit(count)) distinct=false;
                counts|=bit(count);
            }
        }
        bool ok=mask_support::refine(j,w,base,edges,maximum,dom,maximum<19);
        if(ok!=distinct) throw std::logic_error("singleton test mismatch");
        positives+=ok;
    }
    for(int density:{4,20,100,256}) for(Mask forced=0;forced<128;++forced) {
        Domains dom;
        for(int y=0;y<7;++y) for(Mask a=0;a<256;++a)
            if(a==target[y] || (!(forced&bit(y)) && int(rng()%256)<density)) dom[y].push_back(a);
        if(!mask_support::refine(j,w,base,edges,maximum,dom,maximum<19)) throw std::logic_error("lost feasible domains");
        for(int y=0;y<7;++y) if(std::find(dom[y].begin(),dom[y].end(),target[y])==dom[y].end())
            throw std::logic_error("lost known feasible mask");
        ++partials;
    }
    std::cout<<"row_replacements 1792 feasible "<<positives<<" partial_domains "<<partials
             <<" matching_budget_tests "<<check_matching(rng,maximum)<<'\n';
}
