// Finite search on the triangle-edge component of a hypothetical counterexample.
// The possible zero-count leaf is handled separately at the point of verification.
#include "../graphs/triangle_search.hpp"
#include "fast_witness.hpp"
#include <numeric>

static constexpr int order_limit = 22, high_limit = 14, k = 7, target = 15;
using Values = std::uint64_t;
static Values value(int x) { return Values{1} << x; }

static const std::vector<Mask>& choices(int n, int size) {
    static std::array<std::array<std::vector<Mask>,9>,order_limit+1> lists;
    auto& list=lists.at(n).at(size);
    if (list.empty() && n>=size)
        for (Mask s=full(size); s<bit(n); s=next_set(s)) list.push_back(s);
    return list;
}

static bool witness(const Graph& g, int size) {
    if (fast_witness::supports(g.n,size)) return fast_witness::table(g.n,size).has(g);
    for (Mask s : choices(g.n,size)) if (removable(g,s)) return true;
    return false;
}

struct Witnesses {
    bool exists = false;
    Mask common;
    std::array<Mask,order_limit> allowed{};

    Witnesses(const Graph& g, int r, int center) : common(full(g.n) ^ bit(center)) {
        // In the triangle-edge component every neighbour of the centre is already present.
        Mask domain = common;
        if (fast_witness::supports(g.n,r)) {
            fast_witness::table(g.n,r).describe(g,domain,exists,common,allowed);
            return;
        }
        for (int i=0;i<g.n;++i) allowed[i]=domain ^ (domain & bit(i));
        for (Mask s : choices(g.n,r)) {
            if (!removable(g,s)) continue;
            exists=true;
            common &= s;
            for (Mask b=domain & ~s; b; b &= b-1) allowed[first(b)] &= s;
        }
    }

    void cliques(Mask a, Mask available, std::vector<Mask>& out) const {
        out.push_back(a);
        while (available) {
            int i=first(available);
            available &= available-1;
            cliques(a|bit(i),available & allowed[i],out);
        }
    }
};

struct Attachment {
    Piece p;
    std::array<unsigned char,order_limit> high_delta{}, low_delta{};
    Values outer = 0;
    Mask ear_support=0;
    int deficit=0;
    int count, high;
};

struct Envelope {
    std::array<unsigned char,order_limit> high_delta{}, low_delta{};
    Values outer = 0;
    void include(const Attachment& a, int n) {
        outer |= a.outer;
        for (int i=0;i<n;++i) {
            high_delta[i]=std::max(high_delta[i],a.high_delta[i]);
            low_delta[i]=std::max(low_delta[i],a.low_delta[i]);
        }
    }
};

struct Counts {
    Total inputs=0, promoted=0, high_prunes=0, finishes=0, bound=0, visits=0, exact=0, leaf_tests=0;
    std::array<Total,8> initial{};
};

struct ExteriorRule {
    Mask inside, common;
    const std::vector<bool>* permitted;
    int mode, max_degree;
    bool accepts(const Graph& g) const {
        Mask exterior=full(g.n) ^ inside;
        for (Mask b=exterior;b;b &= b-1) {
            int i=first(b);
            Mask a=g.row[i] & inside;
            if (!(*permitted)[a] && (mode!=1 || std::popcount(a)>max_degree)) return false;
            if (mode==3 && (g.row[i] & exterior) && (a & ~common)) return false;
        }
        return true;
    }
};

struct Twins {
    std::vector<std::pair<int,int>> consecutive;
    Twins(const Graph& g,int center) {
        for (int i=0;i<center;++i) {
            for (int j=i-1;j>=0;--j) {
                if (!((g.row[i]^g.row[j]) & ~(bit(i)|bit(j)))) {
                    consecutive.emplace_back(j,i);
                    break;
                }
            }
        }
    }
    bool ordered(Mask a,Mask b=0,Mask c=0) const {
        for (auto [i,j]:consecutive) {
            auto column=[&](int t){return 4*((a>>t)&1)+2*((b>>t)&1)+((c>>t)&1);};
            if (column(i)>column(j)) return false;
        }
        return true;
    }
};

class Search {
    int center, maximum;
    Counts& stats;
    std::vector<ExteriorRule> history;

    bool respects_history(const Graph& g) const {
        for (const auto& rule:history) if (!rule.accepts(g)) return false;
        return true;
    }

    bool fits(const Graph& g) const {
        if (g.n>order_limit || g.triangles[center]!=maximum) return false;
        int forced_high=0;
        for (int i=0;i<g.n;++i) {
            if (g.triangles[i]>maximum) return false;
            int degree=std::popcount(g.row[i]);
            // A degree-two vertex not in a triangle must gain a neighbour.
            if (degree>=3 || (degree==2 && !g.triangles[i])) ++forced_high;
        }
        return forced_high<=high_limit;
    }

    bool high_spectrum(const Graph& g) const {
        Mask forced=0;
        for (int i=0;i<g.n;++i) {
            int d=std::popcount(g.row[i]);
            if (d>=3 || (d==2 && !g.triangles[i])) forced |= bit(i);
        }
        int f=std::popcount(forced);
        if (f<6) return true;
        std::array<int,order_limit> base{}, degree{};
        for (Mask b=forced;b;b &= b-1) {
            int i=first(b);
            Mask neighbours=g.row[i] & forced;
            degree[i]=std::popcount(neighbours);
            for (Mask c=neighbours;c;c &= c-1) base[i]+=std::popcount(g.row[first(c)] & neighbours);
            base[i]/=2;
        }
        for (int h=std::max(f,13);h<=14;++h) {
            int free=h-f;
            std::array<std::pair<int,int>,14> ranges;
            int used=0; bool possible=true;
            for (Mask b=forced;b;b &= b-1) {
                int i=first(b);
                int top=std::min(maximum,base[i]+degree[i]*free+free*(free-1)/2+1+14-h);
                if (top<g.triangles[i]) {possible=false;break;}
                ranges[used++]={top,std::max(2,g.triangles[i])};
            }
            if (!possible) continue;
            std::sort(ranges.begin(),ranges.begin()+used);
            Values assigned=0;
            for (int j=0;j<used;++j) {
                auto [top,lo]=ranges[j];
                Values options=(value(top+1)-1) & ~(value(lo)-1) & ~assigned;
                if (options) assigned|=options & (~options+1);
            }
            if (std::popcount(assigned)+free>=target-2) return true;
        }
        return false;
    }

    // Upper bound for distinct values >=2. Grant every possible outside value
    // for free, then match different seed vertices into the remaining intervals.
    bool enough(const Graph& g, int n, int slots, Values fixed, const Envelope& e,
                int high_out=0, int deficit=0) const {
        fixed &= ~Values{3};
        Values free=fixed | (slots ? e.outer & ~Values{3}:0);
        if (n+std::popcount(free)<target-2) return false;
        Mask forced=0;
        for (int i=0;i<n;++i) {
            int d=std::popcount(g.row[i]);
            if (d>=3 || (d==2 && !g.triangles[i])) forced |= bit(i);
        }
        for (int h=std::max(13,std::popcount(forced)+high_out);h<=14;++h) {
            if (deficit>14-h) continue;
            if (enough_at_height(g,n,slots,fixed,free,e,forced,high_out,h)) return true;
        }
        return false;
    }

    bool enough_at_height(const Graph& g,int n,int slots,Values fixed,Values free,
                          const Envelope& e,Mask forced,int high_out,int h) const {
        std::array<int,order_limit> upper{}, indices{};
        Values all=free;
        for (int i=0;i<n;++i) {
            upper[i]=std::min(maximum,g.triangles[i]+slots*e.high_delta[i]+std::min(15-h,slots*e.low_delta[i]));
            int lo=std::max(2,g.triangles[i]);
            if (lo<=upper[i]) all |= (value(upper[i]+1)-1) & ~(value(lo)-1);
            indices[i]=i;
        }
        if (std::popcount(all)<target-2) return false;
        std::sort(indices.begin(),indices.begin()+n,[&](int a,int b){return upper[a]<upper[b];});
        Values used=free, fixed_forced=fixed;
        for (int j=0;j<n;++j) {
            int i=indices[j], lo=std::max(g.triangles[i],2);
            Values interval=(value(upper[i]+1)-1) & ~(value(lo)-1);
            Values available=interval & ~used;
            if (available) used |= available & (~available+1);
            if (forced & bit(i)) {
                Values legal=interval & ~fixed_forced;
                if (legal) fixed_forced |= legal & (~legal+1);
            }
        }
        return std::popcount(used)>=target-2 &&
            std::popcount(fixed_forced)+h-high_out-std::popcount(forced)>=target-2;
    }

    static bool supported(const Graph& g, Mask a, Mask partner) {
        for (Mask b=a & ~partner; b; b &= b-1)
            if (!(g.row[first(b)] & a)) return false;
        return true;
    }

    void verify(const Graph& g, Values counts) {
        if (std::popcount(counts & ~Values{1})<target-1) return;
        ++stats.exact;
        for (int i=0;i<g.n;++i)
            if (!g.triangles[i] || !supported(g,g.row[i],0)) return;
        if (witness(g,k+1)) return;
        for (int v=-1; v<g.n; ++v) {
            Graph h=g;
            if (v>=0) {
                if (g.n==order_limit) continue;
                h.append(bit(v));
                ++stats.leaf_tests;
            }
            if (std::popcount(counts | (v>=0 ? Values{1}:0))!=target || witness(h,k+1)) continue;
            std::cerr << "COUNTEREXAMPLE adjacency:";
            for (int i=0;i<h.n;++i) std::cerr << ' ' << h.row[i];
            std::cerr << '\n';
            throw std::runtime_error("requires independent counterexample verification");
        }
    }

    void visit(const Graph& g, int n, const std::vector<Attachment>& types,
               const std::vector<Envelope>& suffix, size_t start, int used, Values outer, int high,
               Mask supports, int deficit) {
        int slots=std::min(k-used,order_limit-g.n);
        if (!enough(g,n,slots,outer,suffix[start],high,deficit)) return;
        ++stats.visits;
        if (used>=2 && witness(g,k+1)) return;
        Values counts=outer;
        for (int i=0;i<n;++i) counts |= value(g.triangles[i]);
        verify(g,counts);
        if (!slots) return;
        for (size_t i=start; i<types.size(); ++i) {
            const auto& a=types[i];
            if (g.n+a.count>order_limit) continue;
            int overlap=deficit+a.deficit+std::popcount(supports & a.ear_support);
            if (overlap>1) continue;
            int next_high=high+a.high;
            Values next_outer=outer | a.outer;
            // Thirteen different values >=2 require different high vertices.
            if (next_high-std::popcount(next_outer & ~Values{3})>1) continue;
            Graph h=extend(g,a.p);
            if (fits(h)) visit(h,n,types,suffix,i,used+1,next_outer,next_high,
                                supports|a.ear_support,overlap);
        }
    }

    void finish(const Graph& g, const Witnesses& f, const std::vector<Mask>& allowed) {
        ++stats.finishes;
        std::vector<Attachment> types;
        Envelope possible;
        auto add=[&](Piece p) {
            if (!supported(g,p.a,p.b) || (p.pair && (!(p.a & p.b) || !supported(g,p.b,p.a)))) return;
            Graph h=extend(g,p);
            if (!fits(h) || !respects_history(h)) return;
            Attachment a{}; a.p=p; a.count=h.n-g.n;
            for (int i=g.n;i<h.n;++i) {
                a.outer |= value(h.triangles[i]); a.high+=std::popcount(h.row[i])>=3;
            }
            // Distinct outside components cannot be adjacent. A degree-two
            // vertex represents one low triangle. A low-low pair represents
            // a single pendant triangle and already uses one endpoint repeat.
            if (!p.pair && !a.high) a.ear_support=p.a;
            if (p.pair && a.high<2) {
                if (!a.high) { a.ear_support=p.a; a.deficit=1; }
                else a.ear_support=(std::popcount(p.a)==1 ? p.a : p.b);
            }
            for (int i=0;i<g.n;++i) {
                a.low_delta[i]=(a.ear_support & bit(i))!=0;
                a.high_delta[i]=h.triangles[i]-g.triangles[i]-a.low_delta[i];
            }
            possible.include(a,g.n);
            types.push_back(a);
        };
        for (Mask a:allowed) if (two(a)) add({a,0,false});
        for (Mask a=f.common; a; a=(a-1)&f.common)
            for (Mask b=a; b; b=(b-1)&f.common) if (a&b) add({a,b,true});
        if (!enough(g,g.n,std::min(k,order_limit-g.n),0,possible)) {++stats.bound;return;}
        std::erase_if(types,[&](const Attachment& a){return witness(extend(g,a.p),k+1);});
        std::stable_sort(types.begin(),types.end(),[](const auto& a,const auto& b){return a.high>b.high;});
        // An as-yet unsupported seed edge must share a triangle with a future vertex.
        std::array<Mask,order_limit> cover{};
        for (const auto& a:types) for (Mask part : {a.p.a,a.p.b})
            for (Mask b=part; b; b &= b-1) cover[first(b)] |= part;
        for (int i=0;i<g.n;++i)
            for (Mask b=g.row[i] & ~cover[i]; b; b &= b-1)
                if (!(g.row[i] & g.row[first(b)])) return;
        std::vector<Envelope> suffix(types.size()+1);
        for (size_t i=types.size(); i>0; --i) {
            suffix[i-1]=suffix[i];
            suffix[i-1].include(types[i-1],g.n);
        }
        visit(g,g.n,types,suffix,0,0,0,0,0,0);
    }

    void seed(const Graph& g, int lower, bool original) {
        if (!respects_history(g)) return;
        if (!fits(g) || !high_spectrum(g)) {++stats.high_prunes;return;}
        if (!original) {
            if (witness(g,k+1)) return;
            ++stats.promoted;
        }
        int rank=k;
        while (rank>lower && !witness(g,rank)) --rank;
        Witnesses f(g,rank,center);
        if (!f.exists) throw std::logic_error("missing required seed witness");
        if (original) ++stats.initial[rank];
        Mask domain=full(g.n) ^ bit(center);
        std::vector<Mask> allowed;
        f.cliques(0,domain,allowed);
        finish(g,f,allowed);
        if (rank==k) return;
        std::vector<bool> permitted(bit(g.n));
        for (Mask a:allowed) permitted[a]=true;
        Twins twins(g,center);
        history.push_back({full(g.n),f.common,&permitted,1,0});
        // Violating a smaller witness with one outside vertex, with an outside edge,
        // or with two outside neighbours promotes its size by at least one.
        for (Mask a=domain; a; a=(a-1)&domain) if (!permitted[a] && twins.ordered(a)) {
            history.back().max_degree=std::popcount(a);
            Graph h=g; h.append(a); seed(h,rank+1,false);
        }
        history.back().mode=2;
        for (size_t i=0;i<allowed.size();++i) for (size_t j=0;j<=i;++j) {
            Mask a=allowed[i],b=allowed[j];
            if (((a|b)&~f.common) && (twins.ordered(a,b)||twins.ordered(b,a)))
                seed(extend(g,{a,b,true}),rank+1,false);
        }
        history.back().mode=3;
        // A connected seed in a connected graph meets each outside component
        // by an edge. In a component of order >=3 a path of length two can
        // therefore be chosen with at least one vertex attached to the seed.
        for (Mask x=f.common;;x=(x-1)&f.common) {
            for (Mask y=f.common;;y=(y-1)&f.common) {
                for (Mask z=y;;z=(z-1)&f.common) {
                    if ((x|y|z) && (twins.ordered(x,y,z)||twins.ordered(x,z,y))) {
                        Graph h=extend(g,{x,y,true});
                        Mask ends=z|bit(g.n);
                        Graph path=h; path.append(ends);
                        seed(path,rank+1,false);
                        h.append(ends|bit(g.n+1)); seed(h,rank+1,false);
                    }
                    if (!z) break;
                }
                if (!y) break;
            }
            if (!x) break;
        }
        history.pop_back();
    }

public:
    explicit Search(Counts& output):center(0),maximum(0),stats(output) {}
    void run(Graph g) {
        ++stats.inputs;
        center=g.n;
        for (int i=0;i<g.n;++i) if (!g.row[i] || std::popcount(g.row[i])>7)
            throw std::runtime_error("bad neighbourhood degree");
        g.append(full(center));
        maximum=g.triangles[center];
        if (maximum<14 || maximum>49) throw std::runtime_error("bad neighbourhood triangle count");
        // The certified generator excludes eight-point witnesses in the input cone.
        seed(g,5,true);
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("usage: extensions cones.g6");
        std::ifstream input(argv[1]);
        if (!input) throw std::runtime_error("input open failed");
        Counts stats;
        Search search(stats);
        std::string line;
        while (std::getline(input,line)) {
            if (!line.empty() && line.back()=='\r') line.pop_back();
            search.run(decode(line));
        }
        if (!input.eof() || input.bad()) throw std::runtime_error("input read failed");
        std::cout<<"{\"inputs\":"<<stats.inputs<<",\"rank5\":"<<stats.initial[5]
          <<",\"rank6\":"<<stats.initial[6]<<",\"rank7\":"<<stats.initial[7]
          <<",\"promoted\":"<<stats.promoted<<",\"finishes\":"<<stats.finishes
          <<",\"high_prunes\":"<<stats.high_prunes
          <<",\"bound\":"<<stats.bound<<",\"visits\":"<<stats.visits<<",\"exact\":"<<stats.exact
          <<",\"leaf_tests\":"<<stats.leaf_tests<<",\"counterexamples\":0}\n";
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
