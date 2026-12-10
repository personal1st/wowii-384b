// Restrictions from a single exterior contact row and the total triangle budget.
#include "../graphs/triangle_search.hpp"
#include <climits>

using Domain = std::array<bool,256>;
using Domains = std::array<Domain,7>;
using Neighbours = std::array<unsigned,16>;
// An eight-vertex neighbourhood has at most 28 edges; noncentre labels
// are strictly below the number of edges in that neighbourhood.
using Labels = std::array<std::array<int,28>,7>;

static int count(unsigned m) { return std::popcount(m); }
static constexpr int inf=10000;

#include "m19_seven_matching.hpp"
#include "m17_seven_ranks.hpp"
#include "m17_seven_binary.hpp"
#include "m17_seven_average.hpp"
#include "m17_seven_capacity.hpp"

struct Case {
    Neighbours rows{};
    std::array<int,256> cost{};
    std::array<int,7> inside{};
    std::array<int,8> base{};
    int maximum=0, budget=0, triangles_outside=0;
    bool normalized=false, matching=false, dense_ranks=false, profile_cuts=false;
    bool binary_cuts=false;
    bool promised_cuts=false;
    bool average_cuts=false;
    bool five_cuts=false;
    std::unique_ptr<SevenBinary> binary;
    struct Profile { int isolate,mask; std::array<unsigned,7> cap; };
    std::vector<Profile> profiles;
    std::array<std::vector<unsigned>,8> retained_cone;
    Graph cone, w;

    Case(Graph j, Graph outside):cone(j),w(outside) {
        if (j.n!=8 || w.n!=7) throw std::invalid_argument("expected orders eight and seven");
        cone.append(255);
        maximum=cone.triangles[8];
        if(maximum<16 || maximum>28) throw std::invalid_argument("unsupported centre count");
        for (int i=0;i<9;++i) rows[i]=cone.row[i];
        for (int i=0;i<8;++i) {base[i]=cone.triangles[i]; budget+=maximum-8+i-base[i];}
        for (int i=0;i<7;++i) {
            rows[9+i]=w.row[i]<<9;
            inside[i]=w.triangles[i]; triangles_outside+=inside[i];
        }
        triangles_outside/=3;
        for(int a=1;a<256;++a)
            cost[a]=cost[a&(a-1)]+count(j.row[first(a)] & (a&(a-1)));
        for(unsigned h=0;h<512;++h) if(count(h)<=7) {
            // The centre has no exterior neighbours. If it is deleted,
            // at least two cone neighbours must be retained.
            if(!(h&bit(8)) && !two(h&255)) continue;
            retained_cone[count(h)].push_back(h);
        }
    }

    // With all rows except a newly considered row unchanged, a new nine-set
    // has either one deficient deleted exterior vertex, or only deficient
    // cone vertices.  The sole added row must satisfy all deficits at once.
    struct Coverage { unsigned one=0,two=0; };

    // For each choice of retained vertices on one side, compute in parallel
    // which vertices see at least one and at least two of that choice.
    template<int Width>
    static auto coverage(const Neighbours& g,int start) {
        std::array<Coverage,1<<Width> table{};
        for(unsigned k=1;k<table.size();++k) {
            auto smaller=table[k&(k-1)];
            unsigned row=g[start+first(k)];
            table[k]={smaller.one|row,smaller.two|(smaller.one&row)};
        }
        return table;
    }

    Domains allowed(const Neighbours& partial,unsigned assigned,const Domains* premises=nullptr) const {
        Neighbours g=partial;
        Domains good;
        for(auto& d:good) d.fill(true);
        std::array<std::bitset<256>,7> bad_sup{};
        static const auto lower_half=[] {
            std::array<std::bitset<256>,8> masks{};
            for(int i=0;i<8;++i) for(int a=0;a<256;++a)
                if(!(a&bit(i))) masks[i].set(a);
            return masks;
        }();
        std::array<int,7> min_contacts;
        std::array<Coverage,256> guarantees{};
        for(int u=0;u<7;++u) {
            if(!premises) {min_contacts[u]=count(g[9+u]&255);continue;}
            unsigned forced=255;
            min_contacts[u]=9;
            std::bitset<256> zero_possible;
            for(unsigned a=0;a<256;++a) if((*premises)[u][a]) {
                forced&=a;
                min_contacts[u]=std::min(min_contacts[u],count(a));
                zero_possible.set(255^a);
            }
            for(int i=0;i<8;++i) zero_possible|=(zero_possible&~lower_half[i])>>bit(i);
            auto one_possible=zero_possible;
            for(int i=0;i<8;++i) one_possible|=(zero_possible&lower_half[i])<<bit(i);
            for(unsigned h=0;h<256;++h) {
                if(!zero_possible[h]) guarantees[h].one|=bit(9+u);
                if(!one_possible[h]) guarantees[h].two|=bit(9+u);
            }
            g[9+u]|=forced;
            for(unsigned m=forced;m;m&=m-1) g[first(m)]|=bit(9+u);
        }
        std::array<std::array<unsigned char,256>,7> need{};
        auto cone_cover=coverage<9>(g,0);
        auto outside_cover=coverage<7>(g,9);
        for(unsigned b=0;b<128;++b) {
            int hsize=7-count(b);
            unsigned forced=0;
            for(unsigned m=127^b;m;m&=m-1) {
                int v=first(m);
                if(count(w.row[v]&b)+std::min(hsize,min_contacts[v])<2) forced|=bit(v);
            }
            // These deleted exterior vertices are deficient for EVERY cone
            // subset of size hsize. Only their own unassigned row could help.
            if(two(forced) || (forced&assigned)) continue;
            auto q=outside_cover[b];
            for(unsigned h:retained_cone[hsize]) {
                unsigned keep=h|(b<<9),s=full(16)^keep;
                auto p=cone_cover[h];
                if(premises) {
                    p.one=(p.one&511)|guarantees[h&255].one;
                    p.two=(p.two&511)|guarantees[h&255].two;
                }
                unsigned missing=s & ~(p.two | q.two | (p.one & q.one));
                unsigned need_two=s & ~(p.one | q.one);
                if (!missing) {for (auto& d:good)d.fill(false);return good;}
                if (!(missing&full(9)) && std::has_single_bit(missing)) {
                    int v=first(missing)-9, k=keep&255;
                    int deficit=2-count(w.row[v]&b);
                    // Test the final mask against the retained cone. Only W
                    // neighbours are subtracted from the required two.
                    auto& old=need[v][k];
                    if (!old || old>deficit) old=deficit;
                }
                if ((missing&~255u) || need_two) continue;
                for(unsigned m=(keep>>9)&~assigned;m;m&=m-1)
                    if(!(g[9+first(m)]&missing)) bad_sup[first(m)][missing]=true;
            }
        }
        for(int v=0;v<7;++v) {
            if(assigned&bit(v)) continue;
            // A missing exterior vertex needs one or two still-retained cone
            // neighbours.  Mark the minimal singleton or pair masks; the same
            // upward closure below also handles these restrictions.
            for(unsigned k=1;k<256;++k) if(need[v][k]) {
                for(unsigned left=k;left;left&=left-1) {
                    unsigned a=bit(first(left));
                    if(need[v][k]==1) bad_sup[v][a]=true;
                    else for(unsigned right=left^a;right;right&=right-1)
                        bad_sup[v][a|bit(first(right))]=true;
                }
            }
            for(int b=0;b<8;++b) bad_sup[v]|=(bad_sup[v]&lower_half[b])<<bit(b);
            for(int a=0;a<256;++a) good[v][a]=!bad_sup[v][a];
        }
        return good;
    }

    int min_cost(const Labels& costs) const {
        std::array<int,128> dp{};
        dp.fill(inf); dp[0]=0;
        for(int t=1;t<maximum;++t)
            for(int mask=126;mask>=0;--mask) if(dp[mask]<inf)
                for(unsigned m=127^mask;m;m&=m-1) {
                    int v=first(m),dest=mask|bit(v);
                    dp[dest]=std::min(dp[dest],dp[mask]+costs[v][t]);
                }
        return dp[127];
    }

    // Any extension can have its nontriangular edges deleted without changing
    // any counts. All cone edges are supported within the cone. The exterior
    // graph of the resulting extension occurs elsewhere in the same catalogue.
    // Interchangeable exterior vertices can be placed in strict mask order:
    // equal masks on twins would give equal triangle counts.
    bool supported_domains(Domains& d) const {
        std::array<unsigned,7> possible{},least{},greatest{};
        std::array<int,7> cheap{},expensive{};
        int sum=0;
        for(int u=0;u<7;++u) {
            least[u]=256;
            cheap[u]=inf;
            for(int a=0;a<256;++a) if(d[u][a]) {
                possible[u]|=a;
                least[u]=std::min(least[u],unsigned(a));
                greatest[u]=std::max(greatest[u],unsigned(a));
                cheap[u]=std::min(cheap[u],cost[a]);
                expensive[u]=std::max(expensive[u],cost[a]);
            }
            if(least[u]==256) return false;
            sum+=cheap[u];
        }
        for(int u=0;u<7;++u) {
            unsigned help=0,uncovered=0,lo=0,hi=255;
            int low_label=0,high_label=maximum;
            for(unsigned others=w.row[u];others;others&=others-1) {
                int v=first(others);
                help|=possible[v];
                if(!(w.row[v]&w.row[u])) uncovered|=bit(v);
            }
            for(int v=0;v<7;++v) if(v!=u &&
                !((w.row[v]^w.row[u])&~(bit(u)|bit(v)))) {
                if(profile_cuts && matching && !w.row[u]) {
                    if(v<u) low_label=std::max(low_label,cheap[v]);
                    else high_label=std::min(high_label,expensive[v]);
                    continue;
                }
                if(v<u) lo=std::max(lo,least[v]+1);
                if(v>u) {
                    if(!greatest[v]) return false;
                    hi=std::min(hi,greatest[v]-1);
                }
            }
            bool any=false;
            for(unsigned a=0;a<256;++a) if(d[u][a]) {
                bool ok=lo<=a && a<=hi &&
                    3*(sum-cheap[u]+cost[a])+28<=2*budget+3*triangles_outside;
                if(profile_cuts && matching && !w.row[u])
                    ok=ok && low_label<cost[a] && cost[a]<high_label;
                // Every edge from u to J must have a third vertex in J or W.
                for(unsigned m=a&~help;ok && m;m&=m-1)
                    ok=(cone.row[first(m)]&a)!=0;
                // Every unsupported-in-W edge must have a common contact in J.
                for(unsigned m=uncovered;ok && m;m&=m-1) ok=(a&possible[first(m)])!=0;
                d[u][a]=ok;
                any|=ok;
            }
            if(!any) return false;
        }
        return true;
    }

    void orient_profiles(const std::vector<MatchingBlock>& source) {
        std::vector<int> starts,isolates;
        for(int u=0;u<7;++u) {
            if(!w.row[u]) isolates.push_back(u);
            else if(u<first(w.row[u])) starts.push_back(u);
        }
        for(auto b:source) {
            int ends=1+int(starts.size());
            int z=isolates.back();
            std::sort(b.begin()+1,b.begin()+ends);
            do {
                Profile p{z,int(b[0]),{}};
                for(unsigned i=0;i<starts.size();++i) {
                    int u=starts[i];
                    p.cap[u]=p.cap[first(w.row[u])]=b[i+1];
                }
                profiles.push_back(p);
            } while(std::next_permutation(b.begin()+1,b.begin()+ends));
        }
    }

    bool profile_domains(Domains& d,const std::vector<int>& before,std::vector<int>& after) const {
        Domains sub=d,permitted{};
        std::array<int,7> cheapest,min_other{};
        cheapest.fill(inf);
        for(int u=0;u<7;++u) {
            if(!w.row[u]) {
                for(int a=0;a<256;++a) if(d[u][a]) cheapest[u]=std::min(cheapest[u],cost[a]);
            } else {
                for(int b=0;b<8;++b) for(unsigned a=0;a<256;++a)
                    if(a&bit(b)) sub[u][a]|=sub[u][a^bit(b)];
            }
        }
        for(int index:before) {
            const auto& p=profiles[index];
            if(!d[p.isolate][p.mask]) continue;
            bool fits=true;
            for(int u=0;u<7 && fits;++u) {
                if(w.row[u]) fits=sub[u][p.cap[u]];
                else if(u!=p.isolate) fits=cheapest[u]<cost[p.mask];
            }
            if(!fits) continue;
            after.push_back(index);
            for(int u=0;u<7;++u) {
                if(w.row[u]) permitted[u][p.cap[u]]=true;
                else if(u==p.isolate) permitted[u][p.mask]=true;
                else min_other[u]=std::max(min_other[u],cost[p.mask]);
            }
        }
        if(after.empty()) return false;
        for(int u=0;u<7;++u) {
            if(w.row[u]) {
                for(int b=0;b<8;++b) for(unsigned a=0;a<256;++a)
                    if(!(a&bit(b))) permitted[u][a]|=permitted[u][a|bit(b)];
            } else {
                for(int a=0;a<256;++a) if(cost[a]<min_other[u]) permitted[u][a]=true;
            }
            for(int a=0;a<256;++a) d[u][a]=d[u][a] && permitted[u][a];
        }
        return true;
    }

    // A newly fixed row determines several exact exterior labels, while the
    // triangle counts it adds to all eight cone neighbours are lower bounds.
    // Test the injective assignment of these known ranks before branching.
    bool prefix_ranks(const Neighbours& g,unsigned assigned,Domains& d) const {
        unsigned known=0;
        std::array<int,7> lower{};
        auto take=[&](int t,unsigned& used) {
            if(t<1 || t>=maximum || (used&bit(t))) return false;
            used|=bit(t);
            return true;
        };
        for(unsigned m=assigned;m;m&=m-1) {
            int u=first(m); unsigned a=g[9+u]&255;
            lower[u]=inside[u]+cost[a];
            for(unsigned v=w.row[u]&assigned;v;v&=v-1)
                lower[u]+=count(a&g[9+first(v)]);
            if(!(w.row[u]&~assigned) && !take(lower[u],known)) return false;
        }
        std::array<int,8> conecount=base;
        for(int i=0;i<8;++i) {
            for(unsigned m=g[i]>>9;m;m&=m-1) {
                int u=first(m);
                conecount[i]+=count(g[9+u]&cone.row[i]&255);
                conecount[i]+=count(w.row[u]&(g[i]>>9)&full(u));
            }
        }
        for(int u=0;u<7;++u) if(!(assigned&bit(u))) {
            bool any=false;
            unsigned neighbours=w.row[u]&assigned,finalized=0;
            for(unsigned m=neighbours;m;m&=m-1) {
                int v=first(m);
                if(!(w.row[v]&~(assigned|bit(u)))) finalized|=bit(v);
            }
            for(unsigned a=0;a<256;++a) if(d[u][a]) {
                unsigned used=known;
                bool ok=true;
                if(neighbours==w.row[u]) {
                    int t=inside[u]+cost[a];
                    for(unsigned m=neighbours;m;m&=m-1) t+=count(a&g[9+first(m)]);
                    ok=take(t,used);
                }
                for(unsigned m=finalized;ok && m;m&=m-1) {
                    int v=first(m);
                    ok=take(lower[v]+count(a&g[9+v]),used);
                }
                unsigned free=(full(maximum)^1u)&~used;
                for(int i=0;i<8 && ok;++i) {
                    int t=conecount[i];
                    if(a&bit(i)) t+=count(a&cone.row[i])+count(w.row[u]&(g[i]>>9));
                    if(t>=maximum) {ok=false;break;}
                    unsigned choices=free&~full(t);
                    if(!choices) ok=false;
                    else free^=bit(first(choices));
                }
                d[u][a]=ok;any|=ok;
            }
            if(!any) return false;
        }
        return true;
    }

    unsigned long long nodes=0;
    void build_binary(const Domains& d) {
        binary=std::make_unique<SevenBinary>();
        for(int u=0;u<6;++u) for(unsigned a=0;a<256;++a) if(d[u][a]) {
            auto g=rows;
            g[9+u]|=a;
            for(unsigned m=a;m;m&=m-1) g[first(m)]|=bit(9+u);
            auto ok=allowed(g,bit(u));
            if(!prefix_ranks(g,bit(u),ok)) continue;
            for(int v=u+1;v<7;++v) for(unsigned b=0;b<256;++b) if(d[v][b] && ok[v][b]) {
                if(w.row[u]==bit(v) && w.row[v]==bit(u)) {
                    if(!(a&b) || a>=b || cost[a]==cost[b]) continue;
                    bool support=true;
                    for(unsigned m=a&~b;m && support;m&=m-1) support=(a&cone.row[first(m)])!=0;
                    for(unsigned m=b&~a;m && support;m&=m-1) support=(b&cone.row[first(m)])!=0;
                    if(!support) continue;
                }
                binary->add(u,a,v,b);
            }
        }
    }

    bool search(const Neighbours& partial, unsigned assigned, Domains d,
                const std::vector<int>* active=nullptr) {
        ++nodes;
        if(profile_cuts && !prefix_ranks(partial,assigned,d)) return false;
        if(binary && !binary->filter(d)) return false;
        auto permitted=allowed(partial,assigned,promised_cuts?&d:nullptr);
        int limit=2*budget+3*triangles_outside;
        for(int u=0;u<7;++u) for(int a=0;a<256;++a) {
            if (!(assigned&bit(u)) && !permitted[u][a]) d[u][a]=false;
            if(3*cost[a]+28>limit || (w.row[u]==0 && !cost[a]) ||
                (normalized && count(w.row[u])+count(a)<2))
                d[u][a]=false;
        }
        if(normalized && !supported_domains(d)) return false;
        std::vector<int> next_active;
        if(active && !profile_domains(d,*active,next_active)) return false;
        Labels costs;
        Labels highest;
        for(auto& c:costs) c.fill(inf);
        if(dense_ranks) for(auto& c:highest) c.fill(-inf);
        std::array<std::vector<int>,7> domains;
        for(int u=0;u<7;++u) {
            for(int a=0;a<256;++a) if(d[u][a]) domains[u].push_back(a);
            if(domains[u].empty()) return false;
        }
        for(int u=0;u<7;++u) for(int a=0;a<256;++a) if(d[u][a]) {
            int lo=cost[a]+inside[u],hi=lo;
            for(unsigned m=w.row[u];m;m&=m-1) {
                int neighbour=first(m),overlap=-1,least=9;
                for(int b:domains[neighbour]) {
                    least=std::min(least,count(a&b));
                    overlap=std::max(overlap,count(a&b));
                }
                lo+=least;
                hi+=overlap;
            }
            if(normalized) lo=std::max(lo,(count(w.row[u])+count(a)+1)/2);
            for(int t=std::max(1,lo);t<=std::min(maximum-1,hi);++t) {
                costs[u][t]=std::min(costs[u][t],3*cost[a]+t);
                if(dense_ranks) highest[u][t]=std::max(highest[u][t],3*cost[a]+t);
            }
        }
        if(min_cost(costs)>limit) return false;
        if(dense_ranks && !rank_budget(cone,w,domains,costs,highest,triangles_outside))
            return false;
        // Eight distinct cone labels below the unique maximum need eight slots.
        std::array<int,8> triangle=base;
        for(int i=0;i<8;++i){
            for(int u=0;u<7;++u)if(partial[9+u]&bit(i)) {
                triangle[i]+=count(cone.row[i]&partial[9+u]&255);
                triangle[i]+=count(w.row[u] & (partial[i]>>9) & full(u));
            }
        }
        std::sort(triangle.begin(),triangle.end());
        for(int i=0;i<8;++i) if(triangle[i]>maximum-8+i) return false;
        if(!assigned && binary_cuts && !binary) {
            // Root-level arithmetic already removes many sparse pairs outright.
            // Build the two-row table only for instances surviving that pass.
            build_binary(d);
            return search(partial,assigned,d,active);
        }
        if(assigned==127) {
            if(!permitted[0][0]) return false; // the actual graph might now have nine
            unsigned seen=bit(maximum);
            for(int u=0;u<7;++u) {
                unsigned a=partial[9+u]&255;
                int t=inside[u]+cost[a];
                for(unsigned m=w.row[u];m;m&=m-1) t+=count(a&partial[9+first(m)]);
                if(t<1 || t>=maximum || (seen&bit(t)))return false;
                seen|=bit(t);
            }
            for(int t:triangle) {if(t<1 || (seen&bit(t)))return false;seen|=bit(t);}
            std::cerr<<"candidate";
            for (unsigned row:partial) std::cerr<<' '<<row;
            std::cerr<<'\n';
            return true;
        }
        int chosen=-1;
        for(int u=0;u<7;++u) if(!(assigned&bit(u))) {
            if(chosen<0 || domains[u].size()<domains[chosen].size() ||
               (domains[u].size()==domains[chosen].size()&&count(w.row[u])>count(w.row[chosen])))
                chosen=u;
        }
        if(active && !assigned)
            for(int u=0;u<7;++u) if(!w.row[u]) chosen=u;
        for(int a:domains[chosen]) {
            Neighbours next=partial;
            next[9+chosen]|=a;
            for(unsigned m=a;m;m&=m-1) next[first(m)]|=bit(9+chosen);
            Domains next_domains=d;
            next_domains[chosen].fill(false);
            next_domains[chosen][a]=true;
            if(search(next,assigned|bit(chosen),next_domains,active?&next_active:nullptr)) return true;
        }
        return false;
    }
    bool run() {
        Domains all;
        for(auto& d:all)d.fill(true);
        if(average_cuts && matching) {
            int count_edges=0;
            for(int u=0;u<7;++u) count_edges+=count(w.row[u]);
            count_edges/=2;
            if(count_edges>=2) {
                auto [lower,bound]=matching_cover_sum(cone,cost,count_edges);
                if(lower>bound) {++nodes;return false;}
                if(five_cuts) {
                    auto [low,ceil]=matching_cover_sum(cone,cost,count_edges,5);
                    if(low>ceil) {++nodes;return false;}
                }
            }
        }
        if(matching) {
            std::vector<MatchingBlock> blocks;
            matching_restrictions(cone,w,cost,all,profile_cuts?&blocks:nullptr);
            if(profile_cuts && !blocks.empty()) {
                orient_profiles(blocks);
                std::vector<int> active;
                for(unsigned i=0;i<profiles.size();++i) active.push_back(i);
                return search(rows,0,all,&active);
            }
        }
        return search(rows,0,all);
    }
};

#ifndef SEVEN_SEARCH_NO_MAIN
int main(int argc,char** argv) {
    bool dense=argc==2 && std::string(argv[1])=="--dense-ranks";
    bool capacity=argc==2 && std::string(argv[1])=="--capacity-cuts";
    bool average=capacity || (argc==2 && std::string(argv[1])=="--four-cut");
    bool promised=average || (argc==2 && std::string(argv[1])=="--promised-cuts");
    bool binary=promised || (argc==2 && std::string(argv[1])=="--binary-cuts");
    bool pc=binary || (argc==2 && std::string(argv[1])=="--profile-cuts");
    bool exact_matching=dense || pc || (argc==2 && std::string(argv[1])=="--matching-budget");
    bool normalized=exact_matching || (argc==2 && std::string(argv[1])=="--triangle-supported");
    if(argc!=1 && !normalized) return 2;
    std::string code, out;
    std::string cached_cone;
    std::unique_ptr<SevenCapacity> capacity_test;
    while(std::cin>>code>>out) {
        Case c(decode(code),decode(out));
        c.normalized=normalized;
        if(dense && c.maximum!=17 && c.maximum!=18) return 2;
        c.dense_ranks=dense;
        c.profile_cuts=pc;
        c.binary_cuts=binary;
        c.promised_cuts=promised;
        if(average && c.maximum>19) return 2;
        c.average_cuts=average;
        c.five_cuts=capacity;
        if(capacity) {
            if(cached_cone!=code) {
                cached_cone=code;
                capacity_test=std::make_unique<SevenCapacity>(c.cone,c.cost);
            }
            if(capacity_test->excludes(c.w)) {
                std::cout<<code<<' '<<out<<" 0 1"<<std::endl;
                continue;
            }
        }
        c.matching=exact_matching;
        for(int u=0;u<7;++u) if(two(c.w.row[u])) c.matching=false;
        std::cout<<code<<' '<<out<<' '<<c.run()<<' '<<c.nodes<<std::endl;
    }
}
#endif
