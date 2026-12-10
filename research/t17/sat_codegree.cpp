// Search necessary conditions on the at most ten contacts of an exterior component.
// Vertices 0..7 are common neighbours and vertices 8,9 are the selected pair.
#include "../graphs/triangle_search.hpp"
#include "../t15/fast_witness.hpp"
#include <map>
#include <utility>
#include <memory>

using Values = std::uint64_t;
static Values value(int x) { return Values{1} << x; }
#ifndef SAT_COMMON_SIZE
#define SAT_COMMON_SIZE 8
#endif
#ifndef SAT_ONE_EXCEPTION
#define SAT_ONE_EXCEPTION 0
#endif
static constexpr int common_size=SAT_COMMON_SIZE, exception_count=SAT_ONE_EXCEPTION;
static constexpr int seed_size=common_size+2+exception_count, target=15-seed_size;
static_assert((common_size==7 && (exception_count==0 || exception_count==1)) ||
              (common_size==8 && exception_count==0));
static constexpr Mask seed = (1u << seed_size) - 1;

struct Restrictions {
    Mask common = seed;
    std::array<Mask,32> allowed{};
    explicit Restrictions(const Graph& g, bool direct) {
        bool exists = false;
        if (!direct && fast_witness::supports(g.n,8)) {
            fast_witness::table(g.n,8).describe(g,seed,exists,common,allowed);
        } else {
            Family f(g,8);
            exists = f.exists;
            common &= f.intersection;
            for (int i=0;i<seed_size;++i) allowed[i] = f.compatible[i] & seed;
        }
        if constexpr (common_size==8) {
            if (!exists) throw std::logic_error("lost the eight common neighbours");
        } else {
            // This branch assumes each exterior vertex has at most one
            // neighbour outside B.  The two distinguished vertices are
            // outside B. A matching endpoint has already spent this allowance.
            if (!exists) {
                common=seed;
                for (int i=0;i<seed_size;++i) allowed[i]=seed & ~bit(i);
            }
            common &= full(common_size);
            for (int i=common_size;i<seed_size;++i) allowed[i] &= full(common_size);
        }
    }
    bool permits(Mask a) const {
        for (Mask m=a;m;m&=m-1)
            if ((m & (m-1)) & ~allowed[first(m)]) return false;
        return true;
    }
};

struct Contacts {
    std::array<int,1u<<seed_size> edges{};
    std::array<Mask,1u<<seed_size> isolates{};
    explicit Contacts(const Graph& g) {
        for (Mask a=1;a<=seed;++a) {
            int u=first(a);
            edges[a]=edges[a & (a-1)] + std::popcount(a & g.row[u]);
            for (Mask b=a;b;b&=b-1) if (!(a & g.row[first(b)])) isolates[a] |= bit(first(b));
        }
    }
    // Optimistic spectrum for one more exterior vertex. Paired vertices need
    // at least one common neighbour and any isolated contact needs its mate.
    Values spectrum(const Restrictions& r) const {
        Values spectrum = 0;
        for (Mask a=1;a<=seed;++a) {
            if (!isolates[a] && r.permits(a)) spectrum |= value(edges[a]);
            if (a & ~r.common) continue;
            int minimum=std::max(1,std::popcount(isolates[a]));
            for (int q=minimum;q<=std::popcount(a);++q) spectrum |= value(edges[a]+q);
        }
        return spectrum & ~Values{3};
    }
};

static bool nine(const Graph& g) {
    if (g.n>16) return has_set(g,9);
    static std::array<std::unique_ptr<fast_witness::Table>,17> table;
    if (!table[g.n]) table[g.n]=std::make_unique<fast_witness::Table>(g.n,9);
    return table[g.n]->has(g);
}

struct Twins {
    std::vector<std::pair<int,int>> pairs;
    explicit Twins(const Graph& g) {
        for (int i=1;i<seed_size && i<g.n;++i) for (int j=i-1;j>=0;--j) {
            if ((i<common_size) != (j<common_size)) continue;
            if ((i<common_size+2) != (j<common_size+2)) continue;
            if ((g.row[i]^g.row[j]) & ~(bit(i)|bit(j))) continue;
            pairs.emplace_back(j,i);
            break;
        }
    }
    bool ordered(Mask a,Mask b) const {
        for (auto [i,j]:pairs) {
            int first_col=2*((a>>i)&1)+((b>>i)&1);
            int next_col=2*((a>>j)&1)+((b>>j)&1);
            if (first_col>next_col) return false;
        }
        return true;
    }
};

struct Sieve {
    const Contacts contacts;
    bool direct;
    std::array<Total,8> nodes{};
    Sieve(const Graph& g, bool use_direct) : contacts(g), direct(use_direct) {}
    // Optimistic upper bound once five exterior labels are represented. Keep
    // every future exterior value free, then match seed vertices to fresh
    // values within their intervals of possible final counts.
    bool sufficient_intervals(const Graph& g,Values fixed,int slots,int ceiling) const {
        Restrictions r(g,direct);
        Values free=fixed | (contacts.spectrum(r) & ((value(ceiling)-1)|value(ceiling)));
        std::array<int,seed_size> delta{};
        auto include=[&](Mask a,Mask b) {
            for (Mask m=a|b;m;m&=m-1) {
                int i=first(m);
                int inc=((a & bit(i)) ? std::popcount(g.row[i] & a) : 0)
                       +((b & bit(i)) ? std::popcount(g.row[i] & b) : 0)
                       +int(bool((a & b) & bit(i)));
                delta[i]=std::max(delta[i],inc);
            }
        };
        for (Mask a=1;a<=seed;++a)
            if (!contacts.isolates[a] && r.permits(a)) include(a,0);
        for (Mask a=r.common;a;a=(a-1)&r.common)
            for (Mask b=a;b;b=(b-1)&r.common)
                if ((a&b) && !(contacts.isolates[a] & ~b) && !(contacts.isolates[b] & ~a)) include(a,b);
        std::array<std::pair<int,int>,seed_size> intervals;
        for (int i=0;i<seed_size;++i)
            intervals[i]={g.triangles[i]+slots*delta[i],std::max(2,g.triangles[i])};
        std::sort(intervals.begin(),intervals.end());
        std::vector<int> assigned;
        for (auto [hi,lo]:intervals) {
            while (lo<=hi && ((lo<64 && (free & value(lo))) ||
                    std::find(assigned.begin(),assigned.end(),lo)!=assigned.end())) ++lo;
            if (lo<=hi) assigned.push_back(lo);
        }
        return int(assigned.size())+std::popcount(free)>=15;
    }
    // Pick the exterior component containing the largest still unrepresented
    // high triangle value. Components touching only known values can be omitted.
    bool possible(const Graph& g, Values fixed, int depth, int ceiling=63,int used=0) {
        ++nodes.at(depth);
        if (direct ? has_set(g,9) : nine(g)) return false;
        if constexpr (common_size==7)
            for (int i=0;i<g.n;++i) for (int j=0;j<i;++j)
                if (std::popcount(g.row[i] & g.row[j])>=8) return false;
        if (std::popcount(fixed)>=target) {
            if constexpr (exception_count==1) return sufficient_intervals(g,fixed,8-used,ceiling);
            return true;
        }
        Restrictions r(g,direct);
        Values spectrum=contacts.spectrum(r) & ((value(ceiling)-1)|value(ceiling));
        if (std::popcount(fixed|spectrum)<target) return false;
        if (!depth) return true;
        Values eligible=0;
        for (Values m=spectrum & ~fixed;m;m&=m-1) {
            int t=std::countr_zero(m);
            if (std::popcount((spectrum & ~fixed) & (value(t)-1))+std::popcount(fixed)>=target-1)
                eligible |= value(t);
        }
        Twins twins(g);
        auto child = [&](Mask a,Mask b,bool pair,int ta,int tb) {
            Values values=(value(ta)|value(tb)) & ~Values{3};
            Values fresh=values & ~fixed;
            if (!fresh || (fresh & ~((value(ceiling)-1)|value(ceiling)))) return false;
            int highest=std::bit_width(fresh)-1;
            if (!(value(highest)&eligible) || (!direct && !twins.ordered(a,b))) return false;
            return possible(extend(g,{a,b,pair}),fixed|values,depth-1,highest-1,used+1);
        };
        for (Mask a=1;a<=seed;++a) {
            if (contacts.isolates[a] || !r.permits(a)) continue;
            if (child(a,0,false,contacts.edges[a],0)) return true;
        }
        for (Mask a=r.common;a;a=(a-1)&r.common)
            for (Mask b=a;b;b=(b-1)&r.common) {
                Mask common=a&b;
                if (!common || (contacts.isolates[a] & ~b) || (contacts.isolates[b] & ~a)) continue;
                int q=std::popcount(common);
                if (child(a,b,true,contacts.edges[a]+q,contacts.edges[b]+q)) return true;
            }
        return false;
    }
};

int main(int argc,char** argv) {
    if (argc<5 || argc>6) return 2;
    int depth=std::stoi(argv[2]), min_edges=std::stoi(argv[3]), max_edges=std::stoi(argv[4]);
    bool direct=argc==6 && std::string(argv[5])=="direct";
    if (depth<0 || depth>target || min_edges<0 || max_edges>common_size*(common_size-1)/2 ||
        min_edges>max_edges || (argc==6 && !direct)) return 2;
    std::ifstream source(argv[1]);
    if (!source) throw std::runtime_error("cannot open seed file");
    std::string code;
    std::map<std::pair<int,int>,std::array<int,2>> summary;
    while (source>>code) {
        Graph b=decode(code);
        if (b.n!=common_size) throw std::logic_error("wrong common neighbourhood size");
        int twice=0;
        for(int i=0;i<common_size;++i) twice += std::popcount(b.row[i]);
        if (twice/2<min_edges || twice/2>max_edges) continue;
        for(int xy:{0,1}) {
            Graph g=b; g.append(full(common_size)); g.append(full(common_size)|(xy?bit(common_size):0));
            auto visit=[&](const Graph& h) {
                Sieve s(h,direct);
                ++summary[{twice/2,xy}][s.possible(h,0,depth)];
            };
            if constexpr (exception_count==0) visit(g);
            else {
                // If the exceptional vertex met both anchors we already have
                // eight common neighbours. Swap x,y to fix a sole contact at x.
                Twins twins(g);
                for (Mask a=0;a<=full(common_size);++a) {
                    if (!direct && !twins.ordered(a,0)) continue;
                    for (int adjacent:{0,1}) {
                        Graph h=g;
                        h.append(a|(adjacent ? bit(common_size) : 0));
                        visit(h);
                    }
                }
            }
        }
    }
    if (!source.eof() || source.bad()) throw std::runtime_error("seed read failed");
    for(auto [key,count]:summary)
        std::cout << key.first << ' ' << key.second << ' ' << count[0] << ' ' << count[1] << '\n';
}
