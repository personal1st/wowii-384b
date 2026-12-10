// Enumerate all nineteen-edge replacements on eight neighbours of a fixed centre.
#include "../graphs/triangle_search.hpp"
#include <utility>

struct Rewire {
    Graph graph;
    int centre, cut;
    std::vector<std::pair<int, int>> internal;
    Mask initially_present = 0;
    long long examined = 0, extensions_only = 0;

    void toggle(int a, int b) {
        int sign = (graph.row[a] & bit(b)) ? -1 : 1;
        Mask common = graph.row[a] & graph.row[b];
        int delta = sign * std::popcount(common);
        graph.triangles[a] += delta;
        graph.triangles[b] += delta;
        for (Mask s = common; s; s &= s - 1)
            graph.triangles[first(s)] += sign;
        graph.row[a] ^= bit(b);
        graph.row[b] ^= bit(a);
    }

    void check(Mask omitted) {
        ++examined;
        extensions_only += !(omitted & initially_present);
        if (graph.triangles[centre] != 19)
            throw std::logic_error("centre triangle count");
        Mask seen = 0;
        for (int i = 0; i < 17; ++i) {
            int t = graph.triangles[i];
            if (t > 19 || (seen & bit(t))) return;
            seen |= bit(t);
        }
        int positive_degree = 0;
        for (Mask s = graph.row[centre]; s; s &= s - 1)
            positive_degree += (graph.row[centre] & graph.row[first(s)]) != 0;
        Mask reach = 1;
        for (;;) {
            Mask next = reach;
            for (Mask s = reach; s; s &= s - 1) next |= graph.row[first(s)];
            if (reach == next) break;
            reach = next;
        }
        int maximum = 0;
        Mask witness = 0;
        // Vertex zero is the old leaf. Every removable set omits it.
        for (int k = 16; k > 0 && !witness; --k)
            for (Mask t = full(k); t < bit(16); t = next_set(t))
                if (removable(graph, t << 1)) {
                    maximum = k;
                    witness = t << 1;
                    break;
                }
        std::cout << "graph " << cut << ' ' << omitted << ' ' << positive_degree
                  << ' ' << (reach == full(17)) << ' ' << maximum << ' ' << witness << '\n';
    }

    void remove_edges(int start, int remaining, Mask omitted) {
        if (!remaining) {
            check(omitted);
            return;
        }
        for (int i = start; i <= 28 - remaining; ++i) {
            auto [a, b] = internal[i];
            toggle(a, b);
            remove_edges(i + 1, remaining - 1, omitted | bit(i));
            toggle(a, b);
        }
    }

    void run() {
        toggle(centre, cut);
        Mask inner = graph.row[centre];
        if (std::popcount(inner) != 8) throw std::logic_error("expected eight remaining neighbours");
        for (int a = 0; a < 17; ++a)
            for (int b = a + 1; b < 17; ++b)
                if ((inner & bit(a)) && (inner & bit(b))) {
                    int i = int(internal.size());
                    internal.emplace_back(a, b);
                    if (graph.row[a] & bit(b)) initially_present |= bit(i);
                    else toggle(a, b);
                }
        remove_edges(0, 9, 0);
        std::cout << "end " << cut << ' ' << examined << ' ' << extensions_only << '\n';
    }
};

int main() {
    Graph seed;
    int centre;
    if (!(std::cin >> centre)) return 1;
    for (int i = 0; i < 17; ++i) {
        Mask row;
        if (!(std::cin >> row)) return 1;
        seed.append(row & full(i));
    }
    if (centre < 0 || centre >= 17 || std::popcount(seed.row[centre]) != 9 ||
        seed.triangles[centre] != 19 || std::popcount(seed.row[0]) != 1 ||
        (seed.row[centre] & bit(0))) return 1;
    for (Mask s = seed.row[centre]; s; s &= s - 1)
        Rewire{seed, centre, first(s)}.run();
}
