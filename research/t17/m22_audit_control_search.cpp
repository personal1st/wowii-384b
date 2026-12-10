// Construct a positive control with the specified cone. Never used for exclusion.
#include "../graphs/triangle_search.hpp"
#include <cmath>
#include <random>

static int score(const Graph &g) {
    Mask seen = 0;
    int extra = 0;
    for (int v = 0; v < g.n; ++v) {
        int t = g.triangles[v];
        if (t > 22) {
            extra += t - 22;
            continue;
        }
        if (t > 0)
            seen |= bit(t);
    }
    return 6 * std::popcount(seen) - extra - ((seen & 2) ? 0 : 3);
}

static void flip(Graph &g, int a, int b) {
    int delta = (g.row[a] & bit(b)) ? -1 : 1;
    Mask c = g.row[a] & g.row[b];
    for (Mask m = c; m; m &= m - 1)
        g.triangles[first(m)] += delta;
    g.triangles[a] += delta * std::popcount(c);
    g.triangles[b] += delta * std::popcount(c);
    g.row[a] ^= bit(b);
    g.row[b] ^= bit(a);
}

int main() {
    std::mt19937 rng(240022);
    std::uniform_real_distribution<double> unit;
    std::string code;
    while (std::cin >> code) {
        Graph cone = decode(code);
        cone.append(255);
        for (int v = 0; v < 7; ++v)
            cone.append(0);
        std::vector<std::pair<int, int>> edges;
        for (int v = 9; v < 16; ++v)
            for (int u = 0; u < 8; ++u)
                edges.emplace_back(u, v);
        bool found = false, have_fallback = false;
        Graph fallback;
        for (int restart = 0; restart < 128 && !found; ++restart) {
            auto g = cone;
            // Every exterior graph here has removable number at most one:
            // a star and a matching off the star, or a star with one triangle.
            int leaves = 1 + restart % 6;
            for (int k = 1; k <= leaves; ++k)
                flip(g, 9, 9 + k);
            if (leaves >= 2 && restart % 3 != 0)
                flip(g, 10, 11);
            for (int k = leaves + 1; k + 1 <= 6; k += 2)
                flip(g, 9 + k, 10 + k);
            for (auto [u, v] : edges)
                if (rng() % 8 == 0)
                    flip(g, u, v);
            int value = score(g);
            for (int i = 0; i < 25000; ++i) {
                auto [u, v] = edges[rng() % edges.size()];
                flip(g, u, v);
                int next = score(g);
                if (next == 96 && !have_fallback) {
                    fallback = g;
                    for (int a = 0; a < 16; ++a)
                        for (int b = 0; b < a; ++b)
                            if ((fallback.row[a] & bit(b)) && !(fallback.row[a] & fallback.row[b]))
                                flip(fallback, a, b);
                    fallback.append(bit(0));
                    have_fallback = true;
                }
                if (next == 96 && !has_set(g, 10)) {
                    for (int r = 0; r < 16; ++r) {
                        auto ext = g;
                        ext.append(bit(r));
                        if (has_set(ext, 10))
                            continue;
                        if (!has_set(ext, 9))
                            throw std::runtime_error("candidate counterexample");
                        std::cout << code;
                        for (int j = 0; j < 17; ++j)
                            std::cout << ' ' << ext.row[j];
                        std::cout << '\n' << std::flush;
                        found = true;
                        break;
                    }
                    if (found)
                        break;
                }
                double temp = 1.7 * (1. - double(i % 5000) / 5000) + 0.12;
                if (next >= value || unit(rng) < std::exp(double(next - value) / temp))
                    value = next;
                else
                    flip(g, u, v);
            }
        }
        if (!found && have_fallback) {
            std::cout << code;
            for (int j = 0; j < 17; ++j)
                std::cout << ' ' << fallback.row[j];
            std::cout << '\n';
        }
    }
}
