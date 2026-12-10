// Cross edges are the only unknowns between a fixed cone and a seven-point graph.
#include "../t15/fast_witness.hpp"
#include <numeric>

using Domain=std::vector<Mask>;
using Domains=std::array<Domain,7>;
#include "m19_mask_support.hpp"
#include "m19_star_masks.hpp"
#include "m17_mask_symmetry.hpp"
#include "m17_mask_weak.hpp"
#include "m17_mask_sums.hpp"

class Search {
    const Graph j, outside;
    Graph initial;
    const fast_witness::Table& nine;
    const bool audit, joint, support, stars, modular;
    const std::vector<mask_symmetry::Action>* actions;
    mask_symmetry::Maps exterior_maps;
    const bool use_weak;
    std::unique_ptr<WeakBudget> weak_budget;
    const IndependentSums* sums;
    std::array<Mask,7> twins{};
    std::array<int,256> edges{};
    int maximum, budget, charge_limit;
    std::array<Mask,7> fixed{};
    bool found=false;
    Total nodes=0;
    Total witness_queries=0, direct_comparisons=0;

    bool has_nine(const Graph& g) {
        bool found=nine.has(g);
        if(audit && (witness_queries++%8191)==0) {
            ++direct_comparisons;
            if(has_set(g,9)!=found) throw std::logic_error("nine-set audit mismatch");
        }
        return found;
    }

    void attach(Graph& g,int u,Mask m) const {
        int x=9+u;
        for (Mask a=m;a;a&=a-1) {
            int v=first(a);
            Mask common=g.row[x]&g.row[v];
            int delta=std::popcount(common);
            g.triangles[x]+=delta;
            g.triangles[v]+=delta;
            for (Mask z=common;z;z&=z-1) ++g.triangles[first(z)];
            g.row[x]|=bit(v);
            g.row[v]|=bit(x);
        }
    }

    bool eligible_seed(const Graph& g) const {
        std::array<int,8> vals;
        std::copy_n(g.triangles.begin(),8,vals.begin());
        std::sort(vals.begin(),vals.end());
        for (int i=0;i<8;++i) if(vals[i]>maximum-8+i) return false;
        return true;
    }

    static int overlap_bound(Mask chosen,const Domain& options) {
        int best=0;
        for (Mask other:options) best=std::max(best,std::popcount(chosen&other));
        return best;
    }

    bool intervals(const Graph& g,Mask todo,const Domains& dom) const {
        std::array<std::pair<int,int>,15> vals;
        constexpr int inf = 10000;
        // An eight-vertex neighbourhood contains at most 28 edges.
        std::array<std::array<int,28>,7> cost;
        for(int i=0;i<8;++i) vals[i]={maximum-1,g.triangles[i]};
        for(int x=0;x<7;++x) {
            int upper=0, lower=maximum;
            cost[x].fill(inf);
            for(Mask a:dom[x]) {
                int lo=outside.triangles[x]+edges[a], hi=lo;
                for(Mask ns=outside.row[x];ns;ns&=ns-1) {
                    int y=first(ns);
                    if (!(todo&bit(y))) lo+=std::popcount(a&fixed[y]);
                    hi+=overlap_bound(a,dom[y]);
                }
                upper=std::max(upper,hi);
                lower=std::min(lower,lo);
                for(int v=std::max(1,lo);v<=std::min(maximum-1,hi);++v)
                    cost[x][v]=std::min(cost[x][v],v+3*edges[a]);
            }
            vals[x+8]={std::min(maximum-1,upper),std::max(1,lower)};
        }
        std::sort(vals.begin(),vals.end());
        Mask used=0;
        for(auto [hi,lo]:vals) {
            while(lo<=hi && (used&bit(lo))) ++lo;
            if(lo>hi) return false;
            used|=bit(lo);
        }
        if(audit) return true;
        // If X equals the sum of the final exterior labels and c is the
        // number of triangles on two cone vertices and one exterior vertex,
        // then X+3c <= 2*budget + the sum of the internal exterior labels.
        std::array<int,128> dp;
        dp.fill(inf); dp[0]=0;
        for(int k=1;k<maximum;++k) {
            int v=joint ? maximum-k : k;
            for(int s=126;s>=0;--s) if(dp[s]<inf)
                for(Mask rem=127^s;rem;rem&=rem-1) {
                    int x=first(rem), dest=s|bit(x);
                    // After removing bigger exterior labels, removing v lowers the
                    // sum of the eight largest remaining labels by this loss.
                    int loss=joint ? std::max(0, v-(maximum-9)+std::popcount(unsigned(s))) : 0;
                    dp[dest]=std::min(dp[dest],dp[s]+cost[x][v]+2*loss);
                }
        }
        int allowance=2*budget+std::accumulate(outside.triangles.begin(),outside.triangles.begin()+7,0);
        return dp[127]<=allowance;
    }

    void dfs(const Graph& g,Mask todo,const Domains& before,int charges,
             const mask_symmetry::Stabilizer& j_group={},const mask_symmetry::Stabilizer& w_group={}) {
        ++nodes;
        if(!todo) {
            // All cross edges are fixed; test the true sixteen distinct positive counts.
            Mask seen=0;
            for(int i=0;i<16;++i) {
                int t=g.triangles[i];
                if(t<1 || t>maximum || (seen&bit(t))) return;
                seen|=bit(t);
            }
            if(!has_nine(g)) {
                std::cerr<<"candidate";
                for(int i=0;i<16;++i) std::cerr<<' '<<g.row[i];
                std::cerr<<'\n'; found=true;
            }
            return;
        }
        Domains dom=before;
        if(sums && !sums->filter(g,outside,edges,todo,fixed,dom)) return;
        if(weak_budget && !weak_budget->filter(dom)) return;
        int choice=-1;
        static const StarMasks star_table;
        StarMasks::Forbidden forbidden{};
        int total_options=0;
        if(stars) for(Mask v=todo;v;v&=v-1) total_options+=before[first(v)].size();
        bool use_table=stars && total_options>=14;
        if(use_table) star_table.classify(g,todo,nine,forbidden);
        for(Mask v=todo;v;v&=v-1) {
            int x=first(v);
            Domain good;
            int minimum_mask=0, maximum_mask=255;
            if(joint && !actions) for(Mask z=twins[x]&~todo;z;z&=z-1) {
                int y=first(z);
                if(y<x) minimum_mask=std::max(minimum_mask,int(fixed[y])+1);
                else maximum_mask=std::min(maximum_mask,int(fixed[y])-1);
            }
            std::array<bool,256> valid_subsets{};
            for(size_t i=0;i<dom[x].size();++i) {
                Mask a=dom[x][support ? dom[x].size()-1-i : i];
                if(int(a)<minimum_mask || int(a)>maximum_mask) continue;
                if(charges+edges[a]>charge_limit) continue;
                if(support && !outside.triangles[x] &&
                   (!a || (!outside.row[x] && !edges[a]))) continue;
                if(use_table && StarMasks::contains(forbidden[x],a)) continue;
                if(support && valid_subsets[a]) {good.push_back(a);continue;}
                Graph p=g;
                attach(p,x,a);
                if(!eligible_seed(p)) continue;
                if(use_table || !has_nine(p)) {
                    good.push_back(a);
                    if(support) for(Mask sub=a;;sub=(sub-1)&a) {
                        valid_subsets[sub]=true;
                        if(!sub) break;
                    }
                }
            }
            if(good.empty()) return;
            if(support) std::reverse(good.begin(),good.end());
            dom[x]=std::move(good);
        }
        if(support) {
            if(weak_budget && !weak_budget->filter(dom)) return;
            if(sums && !sums->filter(g,outside,edges,todo,fixed,dom)) return;
            if(!mask_support::refine(j,outside,initial,edges,maximum,dom,modular)) return;
        } else if(!intervals(g,todo,dom)) return;
        mask_symmetry::Action minima;
        bool reduce_masks=j_group.size()>1;
        if(reduce_masks) for(int a=0;a<256;++a) {
            minima[a]=a;
            for(int p:j_group) minima[a]=std::min(minima[a],(*actions)[p][a]);
        }
        auto least=[&](Mask a)->Mask {return reduce_masks ? minima[a] : a;};
        size_t best_count=257;
        for(Mask v=todo;v;v&=v-1) {
            int x=first(v);
            size_t count=dom[x].size();
            if(reduce_masks) count=std::count_if(dom[x].begin(),dom[x].end(),[&](Mask a){return least(a)==a;});
            if(count==0) return;
            if(choice<0 || count<best_count || (count==best_count &&
               std::popcount(outside.row[x]&todo)>std::popcount(outside.row[choice]&todo))) {
                choice=x;best_count=count;
            }
        }
        Mask orbit=0;
        mask_symmetry::Stabilizer next_w;
        if(actions) for(int p:w_group) {
            int y=exterior_maps[p][choice];
            if(y==choice) next_w.push_back(p);
            else orbit|=bit(y);
        }
        bool by_label=sums && orbit && !(outside.row[choice]&todo);
        std::array<int,256> known{};
        Mask reachable=0;
        if(by_label) {
            for(int b=0;b<256;++b) {
                known[b]=outside.triangles[choice]+edges[b];
                for(Mask t=outside.row[choice];t;t&=t-1) known[b]+=std::popcount(Mask(b)&fixed[first(t)]);
            }
            for(Mask t=orbit;t;t&=t-1) for(Mask b:dom[first(t)])
                if(known[b]>0 && known[b]<maximum) reachable|=bit(known[b]);
        }
        Domains unranked;
        for(Mask t=orbit;t;t&=t-1) unranked[first(t)]=dom[first(t)];
        auto options=dom[choice];
        for(Mask a:options) {
            if(least(a)!=a) continue;
            if(by_label && (known[a]<1 || known[a]>=maximum ||
               std::popcount(reachable&full(known[a]))<std::popcount(orbit))) continue;
            bool viable=true;
            for(Mask t=orbit;t;t&=t-1) {
                int y=first(t);
                dom[y].clear();
                for(Mask b:unranked[y])
                    if(by_label ? known[b]<known[a] : (least(b)>=a && (b!=a || !(twins[choice]&bit(y)))))
                        dom[y].push_back(b);
                if(dom[y].empty()) {viable=false;break;}
            }
            if(!viable) continue;
            mask_symmetry::Stabilizer next_j;
            if(reduce_masks) for(int p:j_group) if((*actions)[p][a]==a) next_j.push_back(p);
            Graph next=g;
            attach(next,choice,a);
            fixed[choice]=a;
            dom[choice]={a};
            dfs(next,todo^bit(choice),dom,charges+edges[a],reduce_masks ? next_j : j_group,next_w);
        }
    }
public:
    Search(const Graph& j_,const Graph& w,const fast_witness::Table& table,bool audit_,bool joint_,bool support_,bool stars_,bool modular_,const std::vector<mask_symmetry::Action>* actions_,bool use_weak_,const IndependentSums* sums_)
        :j(j_),outside(w),initial(j_),nine(table),audit(audit_),joint(joint_),support(support_),stars(stars_),modular(modular_),actions(actions_),use_weak(use_weak_),sums(sums_) {
        initial.append(full(8));
        for(int i=0;i<7;++i) initial.append((w.row[i]&full(i))<<9);
        maximum=initial.triangles[8];
        // Maximum sum of eight distinct labels strictly below the centre:
        // (maximum-8) + ... + (maximum-1).
        budget=8*maximum-36-std::accumulate(initial.triangles.begin(),initial.triangles.begin()+8,0);
        charge_limit=(2*budget+std::accumulate(w.triangles.begin(),w.triangles.begin()+7,0)-28)/3;
        for(Mask a=0;a<256;++a)
            for(Mask t=a;t;t&=t-1) edges[a]+=std::popcount(j.row[first(t)]&(t&(t-1)));
        for(int x=0;x<7;++x) for(int y=0;y<7;++y)
            if(x!=y && !((w.row[x]^w.row[y])&~(bit(x)|bit(y)))) twins[x]|=bit(y);
    }
    struct Result {Total prefixes, comparisons;bool candidate;};
    Result run() {
        if(has_nine(initial)) return {0,direct_comparisons,false};
        if(use_weak) weak_budget=std::make_unique<WeakBudget>(j,outside);
        Domains all;
        for(auto& set:all) for(Mask a=0;a<256;++a)
            if(edges[a]<=charge_limit) set.push_back(a);
        if(actions) {
            exterior_maps=mask_symmetry::automorphisms(outside);
            dfs(initial,full(7),all,0,mask_symmetry::group(actions->size()),mask_symmetry::group(exterior_maps.size()));
        } else dfs(initial,full(7),all,0);
        return {nodes,direct_comparisons,found};
    }
};

int main(int argc,char** argv) {
    if(argc!=3 && argc!=4) return 2;
    std::string mode=argc==4 ? argv[3] : "";
    if(mode!="" && mode!="--audit" && mode!="--joint" && mode!="--support" && mode!="--stars" && mode!="--modular" && mode!="--sym" && mode!="--weak" && mode!="--cover") return 2;
    bool cover=mode=="--cover",weak=mode=="--weak",symmetric=mode=="--sym" || weak || cover,modular=mode=="--modular" || symmetric;
    bool audit=mode=="--audit",stars=mode=="--stars" || modular;
    bool support=mode=="--support" || stars,joint=mode=="--joint" || support;
    std::ifstream seeds(argv[1]), exterior(argv[2]);
    if(!seeds || !exterior) return 2;
    std::vector<std::string> ws;
    std::string s;
    while(exterior>>s) ws.push_back(s);
    fast_witness::Table nine(16,9);
    while(seeds>>s) {
        Graph seed=decode(s);
        std::unique_ptr<IndependentSums> sums;
        if(cover) {
            int m=std::accumulate(seed.row.begin(),seed.row.begin()+8,0,[](int n,Mask a){return n+std::popcount(a);})/2;
            if(m!=17 && m!=18) return 2;
            sums=std::make_unique<IndependentSums>(m);
        }
        std::vector<mask_symmetry::Action> actions;
        if(symmetric) actions=mask_symmetry::mask_actions(seed);
        Total all=0,entered=0,candidates=0, comparisons=0;
        for(auto& line:ws) {
            auto [nodes,checks,hit]=Search(seed,decode(line),nine,audit,joint,support,stars,modular,symmetric ? &actions : nullptr,weak,sums.get()).run();
            all+=nodes; entered+=(nodes>0); candidates+=hit; comparisons+=checks;
        }
        std::cout<<s<<' '<<ws.size()<<' '<<entered<<' '<<all<<' '<<candidates;
        if(audit) std::cout<<' '<<comparisons;
        std::cout<<std::endl;
    }
}
