/* Enumerate rooted attachments for the eleven-neighbour case.
   Usage: q11-cover M side-pairs.txt survivors.txt [--all-twins] */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int order = 11;
using Rows = std::array<int, order>;
using Code = std::uint64_t;
using std::vector;

int size(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int bit(int i) { return 1 << i; }
int first(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }

// Ordered equitable cells, followed by individualisation of the first
// nonsingleton cell. Only the least adjacency code is used.
Code canonical(const Rows& graph, vector<int> cells) {
    for (;;) {
        vector<int> refined;
        for (int cell : cells) {
            vector<std::pair<Code, int>> profiles;
            for (int i = 0; i < order; ++i) {
                if (!(cell & bit(i))) continue;
                Code profile = 0;
                for (int part : cells) profile = profile * 12 + size(graph[i] & part);
                profiles.emplace_back(profile, bit(i));
            }
            std::sort(profiles.begin(), profiles.end());
            for (size_t i = 0; i < profiles.size();) {
                Code profile = profiles[i].first;
                int group = 0;
                do {
                    group |= profiles[i++].second;
                } while (i < profiles.size() && profiles[i].first == profile);
                refined.push_back(group);
            }
        }
        if (refined.size() == cells.size()) break;
        cells = std::move(refined);
    }
    for (size_t c = 0; c < cells.size(); ++c) {
        if (size(cells[c]) == 1) continue;
        Code best = ~Code(0);
        for (int m = cells[c]; m; m &= m-1) {
            int singleton = m & -m;
            auto split = cells;
            split[c] = singleton;
            split.insert(split.begin() + c + 1, cells[c] ^ singleton);
            best = std::min(best, canonical(graph, split));
        }
        return best;
    }
    Code code = 0;
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < i; ++j) code = 2 * code + bool(graph[first(cells[i])] & cells[j]);
    }
    return code;
}

struct Search {
    int maximum = 0;
    int degree = 0;       // order of A
    int outside = 0;      // order of B
    bool order_twins = true;
    Rows a{}, b{}, contacts{}, min_suffix{}, max_suffix{}, fixed{};
    std::array<vector<int>, order> choices;
    std::set<Code> survivors;
    enum Stage { completed, pairs, triples, labels, stage_count };
    std::array<Code, stage_count> counts{};

    void finish() {
        ++counts[completed];
        const int all = bit(order)-1;
        Rows f = fixed, j{};
        for (int i = 0; i < outside; ++i) {
            int vertex = 1 + degree + i;
            f[vertex] |= contacts[i] << 1;
            for (int m = contacts[i]; m; m &= m-1) f[1 + first(m)] |= bit(vertex);
        }
        for (int i = 0; i < order; ++i) {
            if (size(f[i]) < degree || size(f[i]) == order-1) return;
            j[i] = all ^ bit(i) ^ f[i];
        }
        for (int x = 0; x < order; ++x) {
            for (int y = 0; y < x; ++y) {
                // A pair with no common F-neighbour supports deletion of
                // the other nine with the cone apex. The apex also counts
                // as an extra common neighbour of x and y in the full cone.
                if (!(f[x] & f[y]) || size(j[x] & j[y]) > 6) return;
            }
        }
        ++counts[pairs];
        for (int x = 0; x < order; ++x) {
            for (int y = 0; y < x; ++y) {
                for (int z = 0; z < y; ++z) {
                    int blockers = (f[x] & f[y]) | (f[x] & f[z]) | (f[y] & f[z]);
                    if (!(blockers & ~(bit(x) | bit(y) | bit(z)))) return;
                }
            }
        }
        ++counts[triples];
        Rows base{};
        for (int x = 0; x < order; ++x) {
            int twice = 0;
            for (int m = j[x]; m; m &= m-1) twice += size(j[first(m)] & j[x]);
            base[x] = size(j[x]) + twice/2;
        }
        std::sort(base.begin(), base.end());
        for (int i = 0; i < order; ++i) {
            if (base[i] > maximum - order + i) return;
        }
        ++counts[labels];
        survivors.insert(canonical(f, {all}));
    }

    bool compatible(int i, int mask) const {
        for (int k = 0; k < i; ++k) {
            if (!(b[i] & b[k]) && !(mask & contacts[k])) return false;
            int endpoints = bit(i) | bit(k);
            // At least three of the nine other base points must be missing
            // neighbours of i or k, to keep the cone codegree at most seven.
            if (size((b[i] | b[k]) & ~endpoints) + size(mask | contacts[k]) < 3) return false;
            if (order_twins && !((b[i] ^ b[k]) & ~endpoints) && mask < contacts[k]) return false;
        }
        return true;
    }

    void fill(int i, int left) {
        if (i == outside) {
            if (left == 0) finish();
            return;
        }
        for (int mask : choices[i]) {
            int rest = left - size(mask);
            if (rest < min_suffix[i+1] || rest > max_suffix[i+1] || !compatible(i, mask)) continue;
            contacts[i] = mask;
            fill(i+1, rest);
        }
    }

    void run() {
        int degrees_inside = 0;
        for (int i = 0; i < degree; ++i) degrees_inside += size(a[i]);
        for (int i = 0; i < outside; ++i) degrees_inside += size(b[i]);
        int crossing = 55 - maximum - degree - degrees_inside/2;
        fixed = {};
        fixed[0] = (bit(degree)-1) << 1;
        for (int i = 0; i < degree; ++i) fixed[1+i] = 1 | (a[i] << 1);
        for (int i = 0; i < outside; ++i) fixed[1+degree+i] = b[i] << (1+degree);
        min_suffix[outside] = max_suffix[outside] = 0;
        for (int i = outside-1; i >= 0; --i) {
            int need = std::max(1, degree - size(b[i]));
            min_suffix[i] = min_suffix[i+1] + need;
            max_suffix[i] = max_suffix[i+1] + degree;
            choices[i].clear();
            for (int mask = 1; mask < bit(degree); ++mask) {
                if (size(mask) >= need) choices[i].push_back(mask);
            }
        }
        if (min_suffix[0] <= crossing && crossing <= max_suffix[0]) fill(0, crossing);
    }
};

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5) throw std::runtime_error("expected M, atlas file, output file, optional --all-twins");
    Search search;
    search.maximum = std::stoi(argv[1]);
    if (search.maximum < 31 || search.maximum > 35) throw std::runtime_error("expected 31 <= M <= 35");
    if (argc == 5) {
        if (std::string(argv[4]) != "--all-twins") throw std::runtime_error("unknown option");
        search.order_twins = false;
    }
    std::ifstream input(argv[2]);
    if (!input) throw std::runtime_error("could not open atlas file");
    while (input >> search.degree) {
        if (search.degree != 3 && search.degree != 4) throw std::runtime_error("invalid side order");
        search.outside = order - 1 - search.degree;
        for (int i = 0; i < search.degree; ++i) input >> search.a[i];
        for (int i = 0; i < search.outside; ++i) input >> search.b[i];
        if (!input) throw std::runtime_error("truncated side pair");
        if (order * search.degree <= 2 * (55-search.maximum)) search.run();
    }
    if (!input.eof()) throw std::runtime_error("malformed atlas file");
    std::ofstream output(argv[3]);
    if (!output) throw std::runtime_error("could not open survivor file");
    for (auto code : search.survivors) output << code << "\n";
    if (!output) throw std::runtime_error("failed to write survivor file");
    for (auto count : search.counts) std::cout << count << " ";
    std::cout << search.survivors.size() << "\n";
}
