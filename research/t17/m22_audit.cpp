// Independent check using partial cross-neighbourhoods over the full base C + W.
#include "../t15/fast_witness.hpp"
#include <limits>
#ifdef M22_VERIFY_RETAINED
#include "m22_retained.hpp"
using NineLookup = RetainedSeven;
#else
using NineLookup = fast_witness::Table;
#endif

using Domains = std::array<std::vector<Mask>, 7>;
using Charges = std::array<std::array<int, 29>, 7>; // a cone on 8 neighbours has at most 28 triangles at its centre
struct Bound {
    Graph j, w, g;
    const NineLookup &nine;
    bool tight;
    bool incidence_root = false;
    std::array<Mask, 7> twins{};
    std::array<int, 256> cost{};
    int label_limit = 0, budget = 0, outer_base_sum = 0;
    explicit Bound(Graph seed, Graph exterior, const NineLookup &table, bool tight_domains)
        : j(seed), w(exterior), g(seed), nine(table), tight(tight_domains) {
        if (j.n != 8 || w.n != 7) throw std::invalid_argument("expected orders eight and seven");
        g.append(255);
        label_limit = g.triangles[8] - 1;
        for (int v = 0; v < 7; ++v)
            g.append((w.row[v] & full(v)) << 9);
        for (int i = 0; i < 8; ++i)
            budget += label_limit - i - g.triangles[i];
        for (int v = 0; v < 7; ++v)
            outer_base_sum += w.triangles[v];
        for (int v = 0; v < 7; ++v)
            for (int u = 0; u < 7; ++u)
                if (u != v && (w.row[v] & ~bit(u)) == (w.row[u] & ~bit(v)))
                    twins[v] |= bit(u);
        for (Mask m = 1; m < 256; ++m)
            cost[m] = cost[m & (m - 1)] + std::popcount(j.row[first(m)] & (m & (m - 1)));
    }
    void toggle(int v, Mask m) {
        for (Mask s = m; s; s &= s - 1)
            g.row[first(s)] ^= bit(v + 9);
        g.row[v + 9] ^= m;
    }
    bool seed_ranks() const {
        // The eight distinct final counts are strictly below the centre's.
        std::array<int, 8> t{};
        for (int i = 0; i < 8; ++i) {
            int twice = 0;
            for (Mask s = g.row[i]; s; s &= s - 1)
                twice += std::popcount(g.row[i] & g.row[first(s)]);
            t[i] = twice / 2;
        }
        std::sort(t.begin(), t.end());
        for (int i = 0; i < 8; ++i)
            if (t[i] > label_limit - 7 + i)
                return false;
        return true;
    }
    bool passes() const { return seed_ranks() && !nine.has(g); }
    // Return the smallest possible sum of (outer triangle count + 3*cost)
    // when all seven outer values must be positive, distinct and below the centre's.
    int min_charge(const Charges &charge) const {
        std::array<int, 128> dp;
        dp.fill(1000);
        dp[0] = 0;
        for (int k = 1; k <= label_limit; ++k)
            for (int s = 126; s >= 0; --s)
                if (dp[s] < 1000)
                    for (Mask t = 127 ^ s; t; t &= t - 1) {
                        int v = first(t);
                        dp[s | bit(v)] = std::min(dp[s | bit(v)], dp[s] + charge[v][k]);
                    }
        return dp[127];
    }
    // For any independent I in W the sum of edge-overlaps at vertices
    // of I is at most the sum at N(I). Add a multiple of that difference
    // to the ordinary charge, then minimise over all distinct outer labels.
    int incidence_bound(const Charges &charge, Mask positive, Mask negative, int scale) const {
        std::array<int,128> dp;
        constexpr int inf = 10000;
        dp.fill(inf);
        dp[0] = 0;
        for (int k = label_limit; k >= 1; --k) {
            std::array<int,7> weighted;
            for (int x = 0; x < 7; ++x) {
                int q = charge[x][k];
                if (q == 1000) { weighted[x] = inf; continue; }
                int edges = (q-k)/3;
                int overlap = k - w.triangles[x] - edges;
                int sign = int(bool(positive & bit(x))) - int(bool(negative & bit(x)));
                // scale <= 3 keeps the coefficient of the inner edge cost nonnegative.
                weighted[x] = q + scale*sign*overlap;
            }
            for (int s = 126; s >= 0; --s) {
                if (dp[s] == inf) continue;
                int loss = std::max(0, k + std::popcount(unsigned(s)) - (label_limit-8));
                for (Mask t = 127 ^ s; t; t &= t-1) {
                    int x = first(t);
                    if (weighted[x] == inf) continue;
                    int &next = dp[s | bit(x)];
                    next = std::min(next, dp[s]+2*loss+weighted[x]);
                }
            }
        }
        return dp.back();
    }
    // Classify the root without branching or modifying any domains.
    int incidence_stage(const Charges &charge) const {
        int limit = 2*budget + outer_base_sum;
        if (incidence_bound(charge,0,0,0) > limit) return 2;
        for (Mask independent = 1; independent < 128; ++independent) {
            Mask neighbours = 0;
            for (Mask s = independent; s; s &= s-1) neighbours |= w.row[first(s)];
            if (independent & neighbours) continue;
            for (int scale : {3, 1, 2})
                if (incidence_bound(charge, independent, neighbours, scale) > limit) return 3;
        }
        return 4;
    }
    std::array<int, 7> chosen{-1, -1, -1, -1, -1, -1, -1};
    // Rows on interchangeable exterior vertices must differ (equal rows give
    // equal triangle counts), and can be ordered by relabelling those vertices.
    bool ordered_row(int v, Mask a) const {
        if (std::popcount(a) + std::popcount(w.row[v]) < 2) return false;
        for (Mask rest = twins[v]; rest; rest &= rest - 1) {
            int u = first(rest);
            if (chosen[u] < 0) continue;
            if (u < v ? a <= Mask(chosen[u]) : a >= Mask(chosen[u])) return false;
        }
        return true;
    }
    // Each full extension is a subgraph of the union of all allowed edges,
    // so triangle counts are between the current and union-graph counts.
    // The exterior cost table can further restrict those intervals.
    bool all_labels(const Domains &allowed, const Charges &charge) const {
        Graph upper = g;
        for (int v = 0; v < 7; ++v) {
            Mask possible = 0;
            for (Mask row : allowed[v]) possible |= row;
            upper.row[9+v] |= possible;
            for (Mask s = possible; s; s &= s-1) upper.row[first(s)] |= bit(9+v);
        }
        auto triangles = [](const Graph &h, int v) {
            int twice = 0;
            for (Mask s = h.row[v]; s; s &= s-1)
                twice += std::popcount(h.row[v] & h.row[first(s)]);
            return twice/2;
        };
        std::array<std::pair<int, int>, 15> intervals;
        for (int v = 0; v < 8; ++v)
            intervals[v] = {std::min(label_limit,triangles(upper, v)), std::max(1,triangles(g, v))};
        for (int v = 0; v < 7; ++v) {
            int lo = 1, hi = label_limit;
            while (lo <= hi && charge[v][lo] == 1000) ++lo;
            while (lo <= hi && charge[v][hi] == 1000) --hi;
            intervals[8+v] = {hi, lo};
        }
        std::sort(intervals.begin(), intervals.end());
        Mask used = 0;
        for (auto [hi, lo] : intervals) {
            while (lo <= hi && (used & bit(lo))) ++lo;
            if (lo > hi) return false;
            used |= bit(lo);
        }
        return true;
    }
    unsigned long long nodes = 0;
    int examine(const Domains &parent, int depth, int spent) {
        ++nodes;
        int cap = (2 * budget + outer_base_sum - 28) / 3;
        Domains allowed;
        for (int v = 0; v < 7; ++v) {
            if (chosen[v] >= 0) {
                allowed[v].push_back(chosen[v]);
                continue;
            }
            for (Mask a : parent[v]) {
                if (tight && !ordered_row(v, a)) continue;
                if (spent + cost[a] > cap)
                    continue;
                toggle(v, a);
                if (passes())
                    allowed[v].push_back(a);
                toggle(v, a);
            }
            if (allowed[v].empty())
                return 1;
        }
        // For each pair of possible outside neighbour masks bound their
        // shared contribution on an outside edge by compatible pairs.
        Charges charge;
        for (auto &row : charge)
            row.fill(1000);
        for (int v = 0; v < 7; ++v)
            for (Mask a : allowed[v]) {
                int hi = cost[a] + w.triangles[v];
                int lo = hi;
                if (chosen[v] < 0)
                    toggle(v, a);
                for (Mask s = w.row[v]; s; s &= s - 1) {
                    int u = first(s), best = 0;
                    if (tight && chosen[u] >= 0) lo += std::popcount(a & Mask(chosen[u]));
                    for (Mask b : allowed[u]) {
                        if (spent + (chosen[v] < 0 ? cost[a] : 0) + (chosen[u] < 0 ? cost[b] : 0) >
                            cap)
                            continue;
                        int overlap = std::popcount(a & b);
                        if (overlap <= best)
                            continue;
                        if (chosen[u] >= 0 || chosen[v] >= 0)
                            best = overlap;
                        else {
                            toggle(u, b);
                            if (passes())
                                best = overlap;
                            toggle(u, b);
                        }
                    }
                    hi += best;
                }
                if (chosen[v] < 0)
                    toggle(v, a);
                for (int k = std::max(1, lo); k <= std::min(label_limit, hi); ++k)
                    charge[v][k] = std::min(charge[v][k], k + 3 * cost[a]);
            }
        if ((tight && !all_labels(allowed, charge)) || min_charge(charge) > 2 * budget + outer_base_sum)
            return 1;
        if (incidence_root) return incidence_stage(charge);
        if (depth == 7) {
            Mask seen = 0;
            for (int v = 0; v < 16; ++v) {
                int twice = 0;
                for (Mask s = g.row[v]; s; s &= s - 1)
                    twice += std::popcount(g.row[v] & g.row[first(s)]);
                int t = twice / 2;
                if (t < 1 || t > label_limit + 1 || (seen & bit(t)))
                    return 1;
                seen |= bit(t);
            }
            std::cerr << "candidate adjacency";
            for (int v = 0; v < g.n; ++v) std::cerr << ' ' << g.row[v];
            std::cerr << '\n';
            return 2;
        }
        // Put highest exterior degree first: these masks constrain many exact
        // triangle intersections. Every mask in its current domain is visited.
        int x = -1;
        for (int i = 0; i < 7; ++i)
            if (chosen[i] < 0 && (x < 0 || std::popcount(w.row[i]) > std::popcount(w.row[x]) ||
                                  (std::popcount(w.row[i]) == std::popcount(w.row[x]) &&
                                   allowed[i].size() < allowed[x].size())))
                x = i;
        for (Mask a : allowed[x]) {
            chosen[x] = a;
            toggle(x, a);
            int r = examine(allowed, depth + 1, spent + cost[a]);
            toggle(x, a);
            chosen[x] = -1;
            if (r == 2)
                return 2;
        }
        return 1;
    }
    int screen() {
        if (nine.has(g))
            return 0;
        Domains all;
        for (auto &d : all)
            for (Mask a = 0; a < 256; ++a)
                d.push_back(a);
        return examine(all, 0, 0);
    }
};

int main(int argc, char **argv) {
    bool incidence = argc == 2 && std::string(argv[1]) == "--incidence-root";
    bool tight = incidence || (argc == 2 && std::string(argv[1]) == "--tight");
    if (argc != 1 && !tight) return 2;
    NineLookup nine(16, 9);
    std::string j, w;
    while (std::cin >> j >> w) {
        Bound probe(decode(j), decode(w), nine, tight);
        probe.incidence_root = incidence;
        int result = probe.screen();
        std::cout << j << ' ' << w << ' ' << result << ' ' << probe.nodes << '\n';
    }
    return std::cin.bad();
}
