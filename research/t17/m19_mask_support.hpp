#pragma once

// Eight cone neighbours and seven exterior points must take distinct labels.
// A rectangular minimum-cost matching also gives dual prices for individual
// row choices. Domain filters only discard masks above the certified allowance.
namespace mask_support {
constexpr int infinity=10000;
constexpr int real_rows=15, max_rows=17, max_label=27;
using Costs=std::array<std::array<int,max_label+1>,max_rows+1>;
using RowPrices=std::array<int,max_rows+1>;
struct Interval {int lo,hi;};

#ifdef M19_VERIFY_PRICES
static void verify_dual(const Costs& cost,int labels,int rows,const RowPrices& u,
                        const std::array<int,max_label+1>& v) {
    int bound=std::accumulate(u.begin()+1,u.end(),0)+std::accumulate(v.begin()+1,v.begin()+labels+1,0);
    if(bound!=-v[0]) throw std::logic_error("dual objective mismatch");
    for(int t=1;t<=labels;++t) {
        if(v[t]>0) throw std::logic_error("invalid free-column price");
        for(int i=1;i<=rows;++i)
            if(u[i]+v[t]>cost[i][t]) throw std::logic_error("invalid dual inequality");
    }
}
#endif

static bool matching(const Costs& cost,int labels,int allowance,RowPrices& row_price,
                     std::array<int,max_label+1>& col_price,int& slack,int rows=real_rows) {
    std::array<int,max_label+1> owner{},parent{};
    for(int row=1;row<=rows;++row) {
        owner[0]=row;
        int col=0;
        std::array<bool,max_label+1> visited{};
        std::array<int,max_label+1> nearest;
        nearest.fill(infinity);
        do {
            visited[col]=true;
            int i=owner[col],best=infinity,next=0;
            for(int t=1;t<=labels;++t) if(!visited[t]) {
                int reduced=cost[i][t]-row_price[i]-col_price[t];
                if(reduced<nearest[t]) {nearest[t]=reduced;parent[t]=col;}
                if(nearest[t]<best) {best=nearest[t];next=t;}
            }
            if(best>=infinity/2) {
#ifdef M19_VERIFY_PRICES
                Mask reachable_rows=0, neighbours=0;
                for(int t=0;t<=labels;++t) if(visited[t]) reachable_rows|=bit(owner[t]-1);
                for(Mask s=reachable_rows;s;s&=s-1) for(int t=1;t<=labels;++t)
                    if(cost[1+first(s)][t]<infinity) neighbours|=bit(t-1);
                if(std::popcount(neighbours)>=std::popcount(reachable_rows))
                    throw std::logic_error("no Hall obstruction");
#endif
                return false;
            }
            for(int t=0;t<=labels;++t) {
                if(visited[t]) {row_price[owner[t]]+=best;col_price[t]-=best;}
                else nearest[t]-=best;
            }
            col=next;
        } while(owner[col]);
        do {
            int prev=parent[col];
            owner[col]=owner[prev];
            col=prev;
        } while(col);
        if(-col_price[0]>allowance) {
#ifdef M19_VERIFY_PRICES
            verify_dual(cost,labels,rows,row_price,col_price);
#endif
            return false;
        }
    }
#ifdef M19_VERIFY_PRICES
    verify_dual(cost,labels,rows,row_price,col_price);
#endif
    slack=allowance+col_price[0];
    return slack>=0;
}

static int induced_edges(const Graph& g,Mask subset) {
    int edges=0;
    for(;subset;subset&=subset-1) edges+=std::popcount(g.row[first(subset)]&(subset-1)&subset);
    return edges;
}

static bool refine(const Graph& j,const Graph& w,const Graph& base,
                   const std::array<int,256>& edges,int maximum,Domains& domains,bool modular=false) {
    int top=maximum-1;
    Costs cost;
    for(auto& row:cost) row.fill(infinity);
    std::array<Mask,7> mandatory{},possible{};
    constexpr int exterior_size=7;
    int initial_sum=0;
    for(int x=0;x<exterior_size;++x) {
        mandatory[x]=255;
        for(Mask a:domains[x]) {mandatory[x]&=a;possible[x]|=a;}
    }
    for(int i=0;i<8;++i) {
        int lo=base.triangles[i],hi=lo;
        initial_sum+=lo;
        Mask required=0,allowed=0;
        for(int x=0;x<exterior_size;++x) {
            if(!(possible[x]&bit(i))) continue;
            allowed|=bit(x);
            int min_add=0,max_add=0;
            if(mandatory[x]&bit(i)) {required|=bit(x);min_add=8;}
            for(Mask a:domains[x]) if(a&bit(i)) {
                int inc=std::popcount(a&j.row[i]);
                min_add=std::min(min_add,inc);
                max_add=std::max(max_add,inc);
            }
            lo+=min_add;hi+=max_add;
        }
        lo+=induced_edges(w,required);
        hi+=induced_edges(w,allowed);
        for(int t=std::max(1,lo);t<=std::min(top,hi);++t)
            cost[8+i][t]=2*(top-t);
    }
    std::array<std::array<Interval,256>,7> bounds;
    for(int x=0;x<exterior_size;++x) for(Mask a:domains[x]) {
        int lo=w.triangles[x]+edges[a],hi=lo;
        for(Mask ns=w.row[x];ns;ns&=ns-1) {
            int y=first(ns);
            int low=std::popcount(a&mandatory[y]),high=std::popcount(a&possible[y]);
            if(low==high) {lo+=low;hi+=high;continue;}
            int min_seen=8,max_seen=0;
            for(Mask b:domains[y]) {
                int size=std::popcount(a&b);
                min_seen=std::min(min_seen,size);max_seen=std::max(max_seen,size);
                if(min_seen==low && max_seen==high) break;
            }
            lo+=min_seen;hi+=max_seen;
        }
        lo=std::max(1,lo);hi=std::min(top,hi);
        bounds[x][a]={lo,hi};
        for(int t=lo;t<=hi;++t) cost[1+x][t]=std::min(cost[1+x][t],t+3*edges[a]);
    }
    int allowance=16*top-2*initial_sum+
        std::accumulate(w.triangles.begin(),w.triangles.begin()+exterior_size,0);
    // Dummy rows occupy omitted values: the sum of all triangle labels is
    // divisible by three. M=17 omits one zero residue; M=18 omits (0,0) or (1,2).
    bool omitted=modular && (maximum==17 || maximum==18);
    int patterns=omitted && maximum==18 ? 2 : 1;
    std::array<std::array<bool,256>,7> supported{};
    bool feasible=false;
    for(int pattern=0;pattern<patterns;++pattern) {
        int row_count=omitted ? top : real_rows;
        for(int i=real_rows+1;i<=row_count;++i) for(int t=1;t<=top;++t) {
            int residue=pattern==0 ? 0 : i-real_rows;
            cost[i][t]=t%3==residue ? 0 : infinity;
        }
        RowPrices row_price{};
        std::array<int,max_label+1> col_price{};
        int slack=0;
        if(!matching(cost,top,allowance,row_price,col_price,slack,row_count)) continue;
        feasible=true;
        for(int x=0;x<exterior_size;++x) for(Mask a:domains[x]) {
            auto [lo,hi]=bounds[x][a];
            for(int t=lo;t<=hi;++t)
                if(t+3*edges[a]-row_price[1+x]-col_price[t]<=slack) {
                    supported[x][a]=true;
                    break;
                }
        }
    }
    if(!feasible) return false;
    for(int x=0;x<exterior_size;++x) {
        auto& options=domains[x];
        options.erase(std::remove_if(options.begin(),options.end(),
                      [&](Mask a){return !supported[x][a];}),options.end());
        if(options.empty()) return false;
    }
    return true;
}
}
