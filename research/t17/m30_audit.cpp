// Independent check at M=30. Extend each order-10 or order-11 base and
// recompute the full triangle spectrum before testing seven retained points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Rows = std::array<unsigned, 16>;
using Count = std::uint64_t;
int size_of(unsigned mask) { return std::popcount(mask); }
unsigned bit(int i) { return 1u << i; }

struct Statistics {
    Count common = 0, isolated = 0, nine = 0, bases = 0;
    Count extended = 0, assignments = 0, matched = 0;
    Count distinct = 0, correct_maximum = 0;
};

struct Component {
    unsigned a, b, labels;
};

// Each outside component is a singleton or an edge, so the number of
// triangles through each exterior vertex is known when its component is added.
struct Search {
    int q;
    unsigned base;
    Rows rows{};
    std::vector<Component> singles, pairs;
    Statistics& total;

    Search(int order, Count code, Statistics& counters)
        : q(order), base(bit(q)-1), total(counters) {
        if (code >> (q*(q-1)/2) || std::popcount(code) != q*(q-1)/2 - 30)
            throw std::runtime_error("invalid complement");
        // Parse the low bit first, in reverse order along the upper triangle.
        for (int i = q-1; i >= 0; --i) {
            for (int j = i-1; j >= 0; --j) {
                if (!(code & 1)) {
                    rows[i] |= bit(j);
                    rows[j] |= bit(i);
                }
                code >>= 1;
            }
            rows[i] |= bit(q);
        }
        rows[q] = base;
    }

    int internal_edges(unsigned mask) const {
        int edges = 0;
        while (mask) {
            int u = std::countr_zero(mask);
            mask &= mask-1;
            edges += size_of(mask & rows[u]);
        }
        return edges;
    }

    bool supported(int order, unsigned keep) const {
        for (unsigned rest = (bit(order)-1) ^ keep; rest; rest &= rest-1)
            if (size_of(rows[std::countr_zero(rest)] & keep) < 2) return false;
        return true;
    }

    void finish(unsigned exterior_labels, bool has_edge) {
        ++total.assignments;
        total.matched += has_edge;
        // Until now, rows for the outside vertices hold all attachment bits.
        // Complete the reverse incidences in the base and recount triangles.
        for (int i = 0; i < q; ++i) rows[i] &= base | bit(q);
        for (int i = q+1; i < 16; ++i) {
            for (unsigned mask = rows[i] & base; mask; mask &= mask-1)
                rows[std::countr_zero(mask)] |= bit(i);
        }
        Rows counts{};
        for (int i = 0; i < 16; ++i) counts[i] = internal_edges(rows[i]);
        unsigned seen = 0;
        for (int i = q+1; i < 16; ++i) seen |= bit(counts[i]);
        if (seen != exterior_labels) throw std::runtime_error("inconsistent exterior counts");
        std::sort(counts.begin(), counts.end());
        if (std::adjacent_find(counts.begin(), counts.end()) != counts.end()) return;
        ++total.distinct;
        if (counts.back() != 30) return;
        ++total.correct_maximum;
        for (unsigned mask = 0; mask < bit(16); ++mask)
            if (size_of(mask) == 7 && supported(16, mask)) return;
        throw std::runtime_error("extension with sixteen distinct counts and no nine deletions");
    }

    void choose(int start, int vertex, unsigned used, bool has_edge) {
        if (vertex == 16) {
            finish(used, has_edge);
            return;
        }
        for (int i = start; i < static_cast<int>(singles.size()); ++i) {
            const auto& s = singles[i];
            if (s.labels & used) continue;
            rows[vertex] = s.a;
            choose(i+1, vertex+1, used | s.labels, has_edge);
        }
    }

    // Put edges first, then isolated vertices. The labels must be distinct,
    // hence a component with identical contacts cannot be used twice.
    void choose_edges(int start, int vertex, unsigned used) {
        choose(0, vertex, used, vertex > q+1);
        if (vertex + 1 >= 16) return;
        for (int i = start; i < static_cast<int>(pairs.size()); ++i) {
            const auto& p = pairs[i];
            if (p.labels & used) continue;
            rows[vertex] = p.a | bit(vertex+1);
            rows[vertex+1] = p.b | bit(vertex);
            choose_edges(i+1, vertex+2, used | p.labels);
        }
    }

    void run() {
        for (int i = 0; i <= q; ++i)
            for (int j = 0; j < i; ++j)
                if (size_of(rows[i] & rows[j]) >= 8) { ++total.common; return; }
        for (int i = 0; i < q; ++i)
            if (!(base & rows[i])) { ++total.isolated; return; }

        Rows forbidden{};
        unsigned covered = 0;
        for (unsigned keep = 0; keep < bit(q+1); ++keep) {
            int removed = q+1 - size_of(keep);
            if ((removed != 8 && removed != 9) || !supported(q+1, keep)) continue;
            if (removed == 9) { ++total.nine; return; }
            covered |= keep;
            for (int u = 0; u < q; ++u)
                if (keep & bit(u)) forbidden[u] |= keep ^ bit(u);
        }
        if (!covered) throw std::runtime_error("cone has no eight-deletion set");
        ++total.bases;
        for (int i = 0; i < q; ++i)
            for (int j = 0; j < q; ++j)
                if (i != j && size_of(rows[i] & rows[j]) == 7)
                    forbidden[i] |= bit(j);

        std::vector<unsigned> endpoints;
        for (unsigned mask = 1; mask <= base; ++mask) {
            if (size_of(mask) > 7) continue;
            bool legal = true, supported_contacts = true;
            for (unsigned s = mask; s; s &= s-1) {
                int i = std::countr_zero(s);
                if (forbidden[i] & mask) { legal = false; break; }
                if (!(rows[i] & mask)) supported_contacts = false;
            }
            if (!legal) continue;
            if (!(mask & covered)) endpoints.push_back(mask);
            if (supported_contacts) singles.push_back({mask, 0, bit(internal_edges(mask))});
        }
        for (unsigned a : endpoints) {
            for (unsigned b : endpoints) {
                if (a >= b || !(a & b)) continue;
                // Every exterior edge, including each contact with the base,
                // belongs to a triangle. The common contacts witness both ends.
                bool legal = true;
                for (unsigned s = a ^ b; s; s &= s-1) {
                    int u = std::countr_zero(s);
                    if (!(rows[u] & ((a & bit(u)) ? a : b))) legal = false;
                }
                int p = internal_edges(a) + size_of(a & b);
                int r = internal_edges(b) + size_of(a & b);
                if (legal && p != r) pairs.push_back({a, b, bit(p) | bit(r)});
            }
        }
        Count before = total.assignments;
        choose_edges(0, q+1, 0);
        total.extended += total.assignments > before;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected 10 or 11");
    int q = std::stoi(argv[1]);
    if (q != 10 && q != 11) throw std::runtime_error("wrong order");
    Statistics stats;
    std::set<Count> codes;
    Count code;
    while (std::cin >> code) {
        if (!codes.insert(code).second) throw std::runtime_error("duplicate input");
        Search(q, code, stats).run();
    }
    if (!std::cin.eof() || codes.size() != (q == 10 ? 29143 : 124591))
        throw std::runtime_error("truncated or invalid input");
    std::cout << "q=" << q << " inputs=" << codes.size() << " eight_common=" << stats.common
              << " isolated=" << stats.isolated << " nine_in_cone=" << stats.nine
              << " bases=" << stats.bases << " extended=" << stats.extended
              << " assignments=" << stats.assignments << " matched=" << stats.matched
              << " distinct=" << stats.distinct << " maximum30=" << stats.correct_maximum << '\n';
}
