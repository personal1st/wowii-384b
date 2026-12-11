/* Generate candidate twelve-vertex bases using the atlas of the two sides
   at a minimum-degree vertex of the complement. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Rows = std::array<int, 12>;
int count(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }
int bit(int i) { return 1 << i; }

struct Search {
    int minimum = 0, outside = 0, maximum;
    Rows a{}, b{}, contacts{}, min_suffix{}, max_suffix{}, fixed{};
    std::array<std::vector<int>, 8> choices;
    std::uint64_t complete = 0, triples = 0, fours = 0, ranks = 0;
    std::ofstream& output;

    Search(int m, std::ofstream& out) : maximum(m), output(out) {}

    void finish() {
        Rows f = fixed, j{};
        ++complete;
        for (int i = 0; i < outside; ++i) {
            int vertex = 1 + minimum + i;
            f[vertex] |= contacts[i] << 1;
            for (int s = contacts[i]; s; s &= s-1) f[1 + first(s)] |= bit(vertex);
        }
        for (int x = 0; x < 12; ++x) {
            if (count(f[x]) < minimum || count(f[x]) == 11) return;
            j[x] = 4095 ^ bit(x) ^ f[x];
        }
        for (int x = 0; x < 12; ++x) {
            for (int y = 0; y < x; ++y) {
                if (count(j[x] & j[y]) > 6) return;
                int both = f[x] & f[y];
                for (int z = 0; z < y; ++z) if (!(both & f[z])) return;
            }
        }
        ++triples;
        for (int x = 0; x < 12; ++x)
            for (int y = 0; y < x; ++y)
                for (int z = 0; z < y; ++z)
                    for (int w = 0; w < z; ++w) {
                        int keep = bit(x) | bit(y) | bit(z) | bit(w);
                        // A point absent from at least three retained neighbourhoods
                        // in J is a blocker for this four-base-point retained set.
                        int bad = (f[x] & f[y] & (f[z] | f[w]))
                                | (f[z] & f[w] & (f[x] | f[y]));
                        if (!(bad & ~keep)) return;
                    }
        ++fours;
        Rows labels{};
        for (int x = 0; x < 12; ++x) {
            int twice = 0;
            for (int s = j[x]; s; s &= s-1) twice += count(j[first(s)] & j[x]);
            labels[x] = count(j[x]) + twice/2;
        }
        std::sort(labels.begin(), labels.end());
        for (int i = 0; i < 12; ++i) if (labels[i] > maximum-12+i) return;
        ++ranks;
        for (int mask : j) output << mask << ' ';
        output << '\n';
    }

    bool compatible(int i, int mask) const {
        for (int k = 0; k < i; ++k) {
            int shared = mask & contacts[k];
            if (!shared) return false;  // Triple (root, i, k).
            int endpoints = bit(i) | bit(k);
            if (!((b[i] ^ b[k]) & ~endpoints) && mask < contacts[k]) return false;
            if (!(b[i] & b[k])) {
                // The triple (a_u, i, k) can only be witnessed on side A.
                for (int u = 0; u < minimum; ++u)
                    if (!(a[u] & shared)) return false;
            }
            for (int p = 0; p < k; ++p)
                if (!(b[i] & b[k] & b[p]) && !(shared & contacts[p])) return false;
        }
        return true;
    }

    void fill(int i, int left) {
        if (i == outside) {
            if (left == 0) finish();
            return;
        }
        for (int mask : choices[i]) {
            int rest = left - count(mask);
            if (rest < min_suffix[i+1] || rest > max_suffix[i+1]) continue;
            if (!compatible(i, mask)) continue;
            contacts[i] = mask;
            fill(i+1, rest);
        }
    }

    void run() {
        outside = 11 - minimum;
        int twice_inside = 0;
        fixed = {};
        fixed[0] = (bit(minimum)-1) << 1;
        for (int i = 0; i < minimum; ++i) {
            fixed[1+i] = 1 | (a[i] << 1);
            twice_inside += count(a[i]);
        }
        for (int i = 0; i < outside; ++i) {
            fixed[1+minimum+i] = b[i] << (1+minimum);
            twice_inside += count(b[i]);
        }
        int left = 66 - maximum - minimum - twice_inside/2;
        min_suffix[outside] = max_suffix[outside] = 0;
        for (int i = outside-1; i >= 0; --i) {
            choices[i].clear();
            int need = std::max(2, minimum - count(b[i]));
            for (int mask = 1; mask < bit(minimum); ++mask) {
                if (count(mask) < need) continue;
                bool possible = true;
                for (int u = 0; u < minimum; ++u) if (!(a[u] & mask)) possible = false;
                if (possible) choices[i].push_back(mask);
            }
            min_suffix[i] = min_suffix[i+1] + need;
            max_suffix[i] = max_suffix[i+1] + minimum;
        }
        if (min_suffix[0] <= left && left <= max_suffix[0]) fill(0, left);
    }
};

int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("expected M, atlas file and output path");
    std::ifstream input(argv[2]);
    std::ofstream output(argv[3]);
    if (!input || !output) throw std::runtime_error("cannot open file");
    Search search(std::stoi(argv[1]), output);
    if (search.maximum < 31 || search.maximum > 35) throw std::runtime_error("M outside 31..35");
    while (input >> search.minimum) {
        if (search.minimum != 4 && search.minimum != 5) throw std::runtime_error("invalid degree");
        for (int i = 0; i < search.minimum; ++i) input >> search.a[i];
        for (int i = 0; i < 11-search.minimum; ++i) input >> search.b[i];
        if (!input) throw std::runtime_error("incomplete side data");
        search.run();
    }
    std::cout << search.complete << ' ' << search.triples << ' '
              << search.fours << ' ' << search.ranks << '\n';
}
