// Check all extensions of maximum-triangle neighbourhoods. Input: graph6 lines for J.
// Usage: extensions 13 cones.g6   (11 replays the preceding threshold).
#include "../graphs/triangle_search.hpp"

struct Stats {
    Total cones = 0, missing = 0, one = 0, edge = 0, triple = 0, seeds = 0;
    Total nodes = 0, value_prunes = 0;
    int max_at_checked_nodes = 0;
};

class Search {
    int target, k, center, maximum;
    Stats& stats;
    bool feasible(const Graph& g) const {
        return g.triangles[center] == maximum &&
            *std::max_element(g.triangles.begin(),g.triangles.begin()+g.n) <= maximum;
    }

    // With the core and outside pieces fixed, different pieces share no edge.
    // Each core vertex gains at most six times its greatest one-piece increment.
    // Grant all integer values in those intervals and all possible outside values.
    bool enough_possible(const Graph& g, const std::vector<Piece>& pieces) const {
        std::array<int,30> delta{};
        std::uint64_t values = 1;
        for (Piece p : pieces) {
            Graph h = extend(g,p);
            for (int i=0; i<g.n; ++i)
                delta[i] = std::max(delta[i], h.triangles[i]-g.triangles[i]);
            for (int i=g.n; i<h.n; ++i) values |= std::uint64_t{1} << h.triangles[i];
        }
        for (int i=0; i<g.n; ++i) {
            int top = std::min(maximum,g.triangles[i] + k*delta[i]);
            for (int t=g.triangles[i]; t<=top; ++t) values |= std::uint64_t{1} << t;
        }
        return std::popcount(values) >= target;
    }

    void visit(const Graph& g, const std::vector<Piece>& pieces, size_t start, int used) {
        ++stats.nodes;
        std::uint64_t values = 1;  // Allow a zero from components omitted as triangle-free.
        for (int v = 0; v < g.n; ++v) values |= std::uint64_t{1} << g.triangles[v];
        int distinct = std::popcount(values);
        stats.max_at_checked_nodes = std::max(stats.max_at_checked_nodes,distinct);
        if (distinct >= target) {
            std::cerr << "Unresolved: order " << g.n << ", adjacency";
            for (int v=0; v<g.n; ++v) std::cerr << ' ' << g.row[v];
            std::cerr << '\n';
            throw std::runtime_error("candidate, verify zero and connectivity separately");
        }
        if (used == k) return;
        for (size_t i=start; i<pieces.size(); ++i) {
            Graph h = extend(g,pieces[i]);
            if (feasible(h) && (used == 0 || !has_set(h,k+1))) visit(h,pieces,i,used+1);
        }
    }

    void finish(const Graph& seed, const Family& family) {
        ++stats.seeds;
        std::vector<Piece> pieces;
        auto consider = [&](Piece p) {
            Graph h = extend(seed,p);
            if (!feasible(h) || (h.triangles[seed.n]==0 && (!p.pair || h.triangles[seed.n+1]==0))) return;
            if (!has_set(h,k+1)) pieces.push_back(p);
        };
        std::vector<Mask> allowed;
        family.cliques(0,full(seed.n),allowed);
        for (Mask a : allowed)
            if (two(a)) consider({a,0,false});
        for (Mask a=family.intersection;; a=(a-1)&family.intersection) {
            for (Mask b=a;; b=(b-1)&family.intersection) {
                consider({a,b,true});
                if (!b) break;
            }
            if (!a) break;
        }
        if (!enough_possible(seed,pieces)) { ++stats.value_prunes; return; }
        visit(seed,pieces,0,0);
    }

    void promoted_seed(const Graph& g, Total& branch) {
        if (!feasible(g) || has_set(g,k+1)) return;
        Family f(g,k);
        if (!f.exists) throw std::logic_error("promoted seed lacks claimed witness");
        ++branch;
        finish(g,f);
    }

public:
    Search(int t, Stats& s) : target(t), k((t-1)/2), center(0), maximum(0), stats(s) {}

    void run(Graph g) {
        ++stats.cones;
        center=g.n;
        if (center > 2*k) throw std::runtime_error("neighbourhood too large");
        for (int v=0; v<center; ++v)
            if (!g.row[v] || std::popcount(g.row[v]) > k)
                throw std::runtime_error("invalid neighbourhood degree");
        g.append(full(center));
        maximum=g.triangles[center];
        if (maximum<target-1 || maximum>=63 || has_set(g,k+1))
            throw std::runtime_error("input is outside cone specification");
        Family f(g,k);
        if (f.exists) { finish(g,f); return; }
        ++stats.missing;
        Family smaller(g,k-1);
        if (!smaller.exists) throw std::runtime_error("missing smaller seed witness");
        std::vector<Mask> allowed;
        smaller.cliques(0,full(g.n),allowed);
        // Case 1: an exterior vertex has two seed neighbours outside one witness.
        for (Mask a=1; a<=full(g.n); ++a) {
            if (smaller.permits(a)) continue;
            Graph h=g; h.append(a);
            promoted_seed(h,stats.one);
        }
        // Case 2: all masks are permitted, but an outside edge has an endpoint
        // with an inside neighbour outside the intersection of the witnesses.
        for (size_t i=0; i<allowed.size(); ++i) for (size_t j=0; j<=i; ++j) {
            Mask a=allowed[i], b=allowed[j];
            if ((a|b) & ~smaller.intersection) promoted_seed(extend(g,{a,b,true}),stats.edge);
        }
        // Case 3: two outside neighbours of x; all three masks lie in the intersection.
        // Both induced possibilities for the edge between those neighbours are needed.
        Mask common=smaller.intersection;
        for (Mask x=common;; x=(x-1)&common) {
            Graph hx=g; hx.append(x);
            for (Mask y=common;; y=(y-1)&common) {
                Graph hy=hx; hy.append(y | bit(g.n));
                for (Mask z=y;; z=(z-1)&common) {
                    for (bool yz : {false,true}) {
                        Graph hz=hy; hz.append(z | bit(g.n) | (yz ? bit(g.n+1) : 0));
                        promoted_seed(hz,stats.triple);
                    }
                    if (!z) break;
                }
                if (!y) break;
            }
            if (!x) break;
        }
        // Case 4: every outside component is a singleton or an edge of the permitted types.
        finish(g,smaller);
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=3) throw std::runtime_error("usage: extensions 11|13 cones.g6");
        int target=std::stoi(argv[1]);
        if (target!=11 && target!=13) throw std::runtime_error("unsupported target");
        std::ifstream input(argv[2]); if (!input) throw std::runtime_error("cannot open input");
        std::array<Stats,13> by_order{};
        std::string line;
        while (std::getline(input,line)) {
            if (!line.empty() && line.back()=='\r') line.pop_back();
            Graph j=decode(line);
            Search(target,by_order[j.n]).run(j);
        }
        if (!input.eof() || input.bad()) throw std::runtime_error("input read error");
        std::cout << "{\"target\":" << target << ",\"by_order\":[";
        bool comma=false;
        for (int q=1; q<=12; ++q) {
            const Stats& s=by_order[q]; if (!s.cones) continue;
            if (comma) std::cout << ',';
            comma=true;
            std::cout << "{\"q\":" << q << ",\"cones\":" << s.cones << ",\"missing\":" << s.missing
                << ",\"one\":" << s.one << ",\"edge\":" << s.edge << ",\"triple\":" << s.triple
                << ",\"seeds\":" << s.seeds << ",\"value_prunes\":" << s.value_prunes
                << ",\"visited\":" << s.nodes << ",\"max_at_visited\":" << s.max_at_checked_nodes << '}';
        }
        std::cout << "],\"unresolved\":0}\n";
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
