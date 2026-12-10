// Compare the bit-parallel witness table with direct neighbour counting.
#include "fast_witness.hpp"
#include <random>

static Total comparisons = 0;

static void check(const Graph& g, int r, Mask domain) {
    std::array<Mask,32> ref{}, actual{};
    Mask expected_common=domain, common=0;
    bool nonempty=false, exists=false;
    for (int v=0; v<g.n; ++v) ref[v]=domain & ~bit(v);
    for (Mask s=full(r); s<bit(g.n); s=next_set(s)) {
        bool ok=true;
        for (int v=0; v<g.n && ok; ++v) {
            if (!(s & bit(v))) continue;
            int outside=0;
            for (int w=0; w<g.n; ++w)
                if (!(s & bit(w)) && (g.row[v] & bit(w))) ++outside;
            ok=outside>=2;
        }
        if (!ok) continue;
        nonempty=true;
        expected_common &= s;
        for (int i=0; i<g.n; ++i) if ((domain & bit(i)) && !(s & bit(i)))
            for (int j=0; j<g.n; ++j) if (!(s & bit(j))) ref[i] &= ~bit(j);
    }
    const auto& table=fast_witness::table(g.n,r);
    table.describe(g,domain,exists,common,actual);
    if (table.has(g)!=nonempty || exists!=nonempty || expected_common!=common || ref!=actual)
        throw std::logic_error("witness table differs from direct enumeration");
    ++comparisons;
}

int main() {
    for (int n=1; n<=6; ++n) {
        int edges=n*(n-1)/2;
        for (Mask pattern=0; pattern<bit(edges); ++pattern) {
            Graph g; int edge=0;
            for (int v=0; v<n; ++v) {
                Mask row=0;
                for (int w=0; w<v; ++w,++edge) if (pattern & bit(edge)) row |= bit(w);
                g.append(row);
            }
            for (int r=1; r<=n; ++r) check(g,r,full(n)^bit((pattern+r)%n));
        }
    }
    const auto small=comparisons;
    std::mt19937 rng(38415);
    for (int n=7; n<=fast_witness::max_order; ++n) for (int pass=0; pass<50; ++pass) {
        Graph g;
        for (int v=0; v<n; ++v) {
            Mask row=0;
            for (int w=0; w<v; ++w) if (int(rng()%49)<pass) row |= bit(w);
            g.append(row);
        }
        Mask domain=pass%2 ? full(n)^bit(pass%n) : rng() & full(n);
        for (int r=5; r<=std::min(n,fast_witness::max_size); ++r) check(g,r,domain);
    }
    std::cout<<"all small labelled graphs: "<<small
             <<" graph/rank comparisons; larger graphs: "<<comparisons-small<<" comparisons\n";
}
