// Reduce streams of labelled twelve-vertex bases to canonical adjacency rows.
// All keys in the set below are explicit permutations of the input graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
#include <string>

using Rows = std::array<unsigned, 12>;
using Profile = std::pair<std::uint64_t, unsigned>;

Rows canonical(const Rows& g, Rows cells, int n) {
    while (n < 12) {
        Rows refined{};
        int m = 0;
        for (int i = 0; i < n; ++i) {
            if (std::has_single_bit(cells[i])) {
                refined[m++] = cells[i];
                continue;
            }
            std::array<Profile, 12> profiles{};
            int size = 0;
            for (unsigned bits = cells[i]; bits; bits &= bits-1) {
                unsigned u = std::countr_zero(bits);
                std::uint64_t key = 0;
                for (int k = 0; k < n; ++k)
                    key = 16*key + std::popcount(g[u] & cells[k]);
                profiles[size++] = {key, 1u << u};
            }
            std::sort(profiles.begin(), profiles.begin()+size);
            for (int k = 0; k < size; ++k) {
                if (k == 0 || profiles[k-1].first != profiles[k].first) ++m;
                refined[m-1] |= profiles[k].second;
            }
        }
        if (m == n) break;
        cells = refined;
        n = m;
    }
    if (n == 12) {
        Rows rows{};
        for (int i = 0; i < n; ++i) {
            unsigned neighbours = g[std::countr_zero(cells[i])];
            for (int j = 0; j < n; ++j)
                if (neighbours & cells[j]) rows[i] |= 1u << j;
        }
        return rows;
    }
    int i = 0;
    while (std::has_single_bit(cells[i])) ++i;
    Rows child = cells, best{};
    for (int j = n; j > i+1; --j) child[j] = cells[j-1];
    for (unsigned bits = cells[i]; bits; bits &= bits-1) {
        unsigned u = std::countr_zero(bits);
        bool duplicate = false;
        for (unsigned seen = cells[i] ^ bits; seen; seen &= seen-1) {
            unsigned v = std::countr_zero(seen);
            if (!((g[u] ^ g[v]) & ~((1u<<u) | (1u<<v)))) duplicate = true;
        }
        if (duplicate) continue;
        child[i] = 1u << u;
        child[i+1] = cells[i] ^ child[i];
        Rows answer = canonical(g, child, n+1);
        if (bits == cells[i] || answer < best) best = answer;
    }
    return best;
}

using Full = std::array<unsigned, 16>;
using Count = std::uint64_t;

struct Audit {
    Count no_edges = 0, single_edge = 0, deletable = 0;
    std::array<Count, 106> maxima{};
    Full rows{};

    int edges(unsigned mask) const {
        int total = 0;
        for (; mask; mask &= mask-1) {
            unsigned u = std::countr_zero(mask);
            total += std::popcount(rows[u] & mask & (mask-1));
        }
        return total;
    }

    bool supports(unsigned order, unsigned kept) const {
        for (unsigned bits = ((1u<<order)-1) ^ kept; bits; bits &= bits-1)
            if (std::popcount(rows[std::countr_zero(bits)] & kept) < 2) return false;
        return true;
    }

    void check(unsigned a, unsigned b, unsigned c, bool matched) {
        if (matched) ++single_edge;
        else ++no_edges;
        rows[13] = a | (matched ? 1u << 14 : 0);
        rows[14] = b | (matched ? 1u << 13 : 0);
        rows[15] = c;
        for (int i = 0; i < 12; ++i) rows[i] &= 8191;
        for (int v = 13; v < 16; ++v)
            for (unsigned bits = rows[v] & 4095; bits; bits &= bits-1)
                rows[std::countr_zero(bits)] |= 1u << v;

        Full counts{};
        for (int i = 0; i < 16; ++i) counts[i] = edges(rows[i]);
        if (counts[12] != 29 || !counts[13] || !counts[14] || !counts[15] ||
            counts[13] == counts[14] || counts[13] == counts[15] || counts[14] == counts[15])
            throw std::runtime_error("bad assignment");
        std::sort(counts.begin(), counts.end());
        if (std::adjacent_find(counts.begin(), counts.end()) != counts.end()) return;
        ++maxima[counts.back()];
        if (counts.back() != 29) return;
        for (unsigned k = 0; k < 65536; ++k) {
            if (std::popcount(k) == 7 && supports(16, k)) {
                ++deletable;
                return;
            }
        }
        throw std::runtime_error("no 7-set in reconstructed graph");
    }

    void enumerate(const Rows& base) {
        for (int i = 0; i < 12; ++i) rows[i] = base[i] | 4096;
        rows[12] = 4095;
        Rows forbidden{};
        unsigned covered = 0;
        for (unsigned k = 0; k < 8192; ++k) {
            int size = std::popcount(k);
            if ((size != 4 && size != 5) || !supports(13, k)) continue;
            if (size == 4) throw std::runtime_error("unexpected 4-set");
            covered |= k;
            for (int i = 0; i < 12; ++i)
                if (k & (1u << i)) forbidden[i] |= k ^ (1u << i);
        }
        if (!covered) throw std::runtime_error("no 5-set");

        // Construct all contact sets by adding one vertex at a time, forbidding
        // every pair that is contained in a supported five-set.
        std::vector<unsigned> allowed{0}, ends;
        std::array<std::vector<unsigned>, 30> singles;
        std::vector<int> labels;
        for (int i = 0; i < 12; ++i) {
            auto n = allowed.size();
            for (std::size_t p = 0; p < n; ++p)
                if (!(allowed[p] & forbidden[i])) allowed.push_back(allowed[p] | (1u << i));
        }
        for (unsigned mask : allowed) {
            auto t = edges(mask);
            if (t > 29) throw std::runtime_error("impossible contact size");
            if (t) {
                if (singles[t].empty()) labels.push_back(t);
                singles[t].push_back(mask);
            }
            if (!(mask & covered)) ends.push_back(mask);
        }
        for (int r : labels) for (int s : labels) if (r < s)
            for (int t : labels) if (s < t)
                for (unsigned a : singles[r]) for (unsigned b : singles[s])
                    for (unsigned c : singles[t]) check(a, b, c, false);
        for (unsigned a : ends) for (unsigned b : ends) if (a < b) {
            int common = std::popcount(a & b);
            int r = edges(a) + common, s = edges(b) + common;
            if (!r || !s || r == s) continue;
            for (int t : labels) if (t != r && t != s)
                for (unsigned c : singles[t]) check(a, b, c, true);
        }
    }
};

int audit(const char* path) {
    std::ifstream file(path);
    if (!file) throw std::runtime_error("no input for independent audit");
    Rows base{};
    int total = 0;
    Audit a;
    while (file >> base[0]) {
        for (int i = 1; i < 12; ++i)
            if (!(file >> base[i])) throw std::runtime_error("incomplete base");
        int doubled = 0;
        for (int i = 0; i < 12; ++i) {
            if ((base[i] >= 4096) || (base[i] & (1u<<i))) throw std::runtime_error("bad base");
            doubled += std::popcount(base[i]);
            for (int j = 0; j < i; ++j)
                if (((base[i] >> j) ^ (base[j] >> i)) & 1) throw std::runtime_error("bad edge");
        }
        if (doubled != 58) throw std::runtime_error("wrong size");
        a.enumerate(base);
        ++total;
    }
    if (!file.eof()) throw std::runtime_error("invalid base");
    std::cout << total << ' ' << a.no_edges << ' ' << a.single_edge << ' ' << a.deletable << '\n';
    for (int m = 29; m <= 105; ++m)
        if (a.maxima[m]) std::cout << m << ' ' << a.maxima[m] << '\n';
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--direct") return audit(argv[2]);
    if (argc < 3) throw std::runtime_error("expected output followed by input streams");
    std::set<Rows> bases;
    std::uint64_t inputs = 0;
    for (int k = 2; k < argc; ++k) {
        std::ifstream file(argv[k]);
        if (!file) throw std::runtime_error("missing stream");
        Rows g{};
        while (file >> g[0]) {
            for (int i = 1; i < 12; ++i)
                if (!(file >> g[i])) throw std::runtime_error("truncated rows");
            int total = 0;
            for (int i = 0; i < 12; ++i) {
                if (g[i] >= 4096 || (g[i] & (1u<<i))) throw std::runtime_error("bad row");
                total += std::popcount(g[i]);
                for (int j = 0; j < i; ++j)
                    if (((g[i] >> j) ^ (g[j] >> i)) & 1) throw std::runtime_error("asymmetry");
            }
            if (total != 58) throw std::runtime_error("expected 29 edges");
            bases.insert(canonical(g, {4095}, 1));
            ++inputs;
        }
        if (!file.eof()) throw std::runtime_error("malformed rows");
    }
    std::ofstream out(argv[1]);
    for (const Rows& g : bases) {
        for (auto row : g) out << row << ' ';
        out << '\n';
    }
    out.close();
    if (!out) throw std::runtime_error("failed to write rows");
    std::cout << inputs << ' ' << bases.size() << '\n';
}
