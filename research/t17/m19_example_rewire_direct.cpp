// Independent replay: enumerate labelled missing-edge masks in numerical order.
#include "../graphs/triangle_search.hpp"
#include <utility>

using Rows = std::array<Mask, 17>;

static int triangles_at(const Rows &g, int v) {
    int twice = 0;
    for (Mask s = g[v]; s; s &= s - 1) twice += std::popcount(g[v] & g[first(s)]);
    return twice / 2;
}

static void replay(Rows rows, int centre, int cut) {
    rows[centre] ^= bit(cut);
    rows[cut] ^= bit(centre);
    Mask inner = rows[centre];
    std::array<std::pair<int, int>, 28> edges;
    Mask originally_present = 0;
    int edge_count = 0;
    for (int a = 0; a < 17; ++a)
        for (int b = a + 1; b < 17; ++b)
            if ((inner & bit(a)) && (inner & bit(b))) {
                edges[edge_count] = {a, b};
                if (rows[a] & bit(b)) originally_present |= bit(edge_count);
                rows[a] |= bit(b);
                rows[b] |= bit(a);
                ++edge_count;
            }
    if (edge_count != 28) throw std::logic_error("wrong internal edge count");
    // For an outside vertex each missing internal edge costs one triangle
    // exactly when both endpoints are its neighbours.
    struct Outside { int complete_count; Mask relevant_edges; };
    std::vector<Outside> outside;
    for (int i = 0; i < 17; ++i) {
        if ((inner & bit(i)) || i == centre) continue;
        Mask relevant = 0;
        for (int k = 0; k < 28; ++k) {
            auto [a, b] = edges[k];
            if ((rows[i] & bit(a)) && (rows[i] & bit(b))) relevant |= bit(k);
        }
        outside.push_back({triangles_at(rows, i), relevant});
    }
    int examined = 0, additions = 0;
    for (Mask omitted = full(9); omitted < bit(28); omitted = next_set(omitted)) {
        ++examined;
        additions += !(omitted & originally_present);
        Mask labels = bit(19);
        bool valid = true;
        for (auto x : outside) {
            int t = x.complete_count - std::popcount(x.relevant_edges & omitted);
            if (t >= 19 || (labels & bit(t))) {
                valid = false;
                break;
            }
            labels |= bit(t);
        }
        if (!valid) continue;
        Rows g = rows;
        for (Mask s = omitted; s; s &= s - 1) {
            auto [a, b] = edges[first(s)];
            g[a] ^= bit(b);
            g[b] ^= bit(a);
        }
        int degree = 0;
        for (Mask s = inner; s; s &= s - 1) {
            int v = first(s), t = triangles_at(g, v);
            if (t >= 19 || (labels & bit(t))) {
                valid = false;
                break;
            }
            labels |= bit(t);
            degree += (inner & g[v]) != 0;
        }
        if (!valid) continue;
        Mask reach = bit(centre);
        for (int iteration = 0; iteration < 17; ++iteration)
            for (int v = 0; v < 17; ++v)
                if (reach & bit(v)) reach |= g[v];
        // Enumerate retained sets; every vertex with fewer than two retained
        // neighbours has to be retained itself.
        int maximum = 0;
        Mask witness = 0;
        for (Mask keep = 0; keep < bit(17); ++keep) {
            int size = 17 - std::popcount(keep);
            if (size <= maximum) continue;
            bool works = true;
            for (int v = 0; v < 17; ++v)
                if (!(keep & bit(v)) && std::popcount(keep & g[v]) < 2) {
                    works = false;
                    break;
                }
            if (works) {
                maximum = size;
                witness = full(17) ^ keep;
            }
        }
        std::cout << "graph " << cut << ' ' << omitted << ' ' << degree << ' '
                  << (reach == full(17)) << ' ' << maximum << ' ' << witness << '\n';
    }
    std::cout << "end " << cut << ' ' << examined << ' ' << additions << '\n';
}

int main() {
    Rows rows;
    int centre;
    if (!(std::cin >> centre)) return 1;
    for (Mask &row : rows)
        if (!(std::cin >> row)) return 1;
    if (centre < 0 || centre >= 17 || std::popcount(rows[centre]) != 9) return 1;
    for (int v = 0; v < 17; ++v)
        if (rows[centre] & bit(v)) replay(rows, centre, v);
}
