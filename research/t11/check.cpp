// Usage: check H [cores.g6]. Accepts graph6 from the file or standard input.
// H=7,8 replays t=9; H=9,10 checks t=11; H=11,12 checks t=13.
// C++20, no external libraries. For H<=12 each core count is at most 55
// and decorating adds at most two, so triangle-value masks fit in uint64_t.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Rows = std::array<Mask, 19>;
using Counts = std::array<int, 19>;
using Counter = std::uint64_t;

static Mask bit(int v) { return 1u << v; }
static bool two(Mask mask) { return mask && (mask & (mask - 1)); }

static Rows decode(const std::string& line, int h) {
    int bits = h * (h - 1) / 2;
    if (line.size() != 1u + (bits + 5) / 6 || line[0] != 63 + h)
        throw std::runtime_error("unexpected graph6 order/length: " + line);
    Rows rows{};
    int position = 0;
    for (int v = 1; v < h; ++v) {
        for (int u = 0; u < v; ++u, ++position) {
            int data = static_cast<unsigned char>(line[1 + position / 6]) - 63;
            if (data < 0 || data > 63) throw std::runtime_error("invalid graph6 byte");
            if (data & (32 >> (position % 6))) {
                rows[v] |= bit(u);
                rows[u] |= bit(v);
            }
        }
    }
    int unused = (6 - bits % 6) % 6;
    if ((line.back() - 63) & ((1 << unused) - 1))
        throw std::runtime_error("nonzero graph6 padding");
    return rows;
}

static Counts triangles(const Rows& rows, int n) {
    Counts counts{};
    for (int v = 0; v < n; ++v) {
        for (Mask neighbours = rows[v]; neighbours; neighbours &= neighbours - 1)
            counts[v] += std::popcount(rows[v] & rows[std::countr_zero(neighbours)]);
        counts[v] /= 2;
    }
    return counts;
}

static bool removable(const Rows& rows, Mask deleted) {
    for (Mask todo = deleted; todo; todo &= todo - 1)
        if (!two(rows[std::countr_zero(todo)] & ~deleted)) return false;
    return true;
}

class Check {
    int h, k, slack, target;
    Rows core{};
    Counts base{};
    std::array<Mask, 6> ears{};
    std::array<Mask, 66> optional{};
    int optional_count = 0;
    std::array<std::vector<Mask>, 20> subsets;
    Counter input = 0, fewer_values = 0, cannot_match = 0, core_witness = 0;
    Counter placements = 0, valid = 0, witnesses = 0;
    std::string core_code;

    Mask find_witness(const Rows& rows, int n) const {
        for (Mask deleted : subsets[n])
            if (removable(rows, deleted)) return deleted;
        return 0;
    }

    // Each high vertex's final count lies in [base[v],base[v]+1+slack].
    // Grant values 0 and 1 for free. Maximize distinct representatives >=2
    // from the remaining intervals by taking the smallest unused value when
    // considering each interval in increasing order of right endpoint.
    bool possible_distinct_high() const {
        Counts ordered = base;
        std::sort(ordered.begin(), ordered.begin() + h);
        int last = 1, matched = 0;
        for (int i = 0; i < h; ++i) {
            int candidate = std::max(last + 1, ordered[i]);
            if (candidate <= ordered[i] + 1 + slack) {
                last = candidate;
                ++matched;
            }
        }
        return matched + 2 >= target;
    }

    static void connect(Rows& rows, int a, int b) {
        rows[a] |= bit(b);
        rows[b] |= bit(a);
    }

    void verify(int count, int root, int leaf, const Counts& predicted) {
        ++valid;
        Rows rows = core;
        int n = h;
        for (int i = 0; i < count; ++i) {
            for (Mask ends = ears[i]; ends; ends &= ends - 1)
                connect(rows, std::countr_zero(ends), n);
            ++n;
        }
        if (root >= 0) {
            connect(rows, root, n);
            connect(rows, root, n + 1);
            connect(rows, n, n + 1);
            n += 2;
        }
        if (leaf >= 0) connect(rows, leaf, n++);
        auto actual = triangles(rows, n);
        std::uint64_t values = 0;
        for (int v = 0; v < n; ++v) {
            if (v < h && (actual[v] != predicted[v] || std::popcount(rows[v]) < 3))
                throw std::logic_error("high vertex reconstruction mismatch");
            values |= std::uint64_t{1} << actual[v];
        }
        if (std::popcount(values) != target) throw std::logic_error("diversity mismatch");
        Mask witness = find_witness(rows, n);
        if (!witness) {
            std::cerr << "COUNTEREXAMPLE core=" << core_code << " rows=";
            for (int v = 0; v < n; ++v) std::cerr << ' ' << rows[v];
            std::cerr << '\n';
            throw std::runtime_error("no removable set of target size");
        }
        // Replay by explicitly visiting all retained vertices.
        if (std::popcount(witness) != k + 1) throw std::logic_error("witness size");
        for (int v = 0; v < n; ++v) {
            if (!(witness & bit(v))) continue;
            int retained = 0;
            for (int u = 0; u < n; ++u)
                if (!(witness & bit(u)) && (rows[v] & bit(u))) ++retained;
            if (retained < 2) throw std::logic_error("witness replay mismatch");
        }
        ++witnesses;
    }

    void add_leaves(int count, Mask used, Mask repeated, int root) {
        // Root contributes a single triangle, but two neighbours.
        Counts predicted{};
        std::uint64_t values = (count || root >= 0) ? 2 : 0;
        Mask need_leaf = 0;
        for (int v = 0; v < h; ++v) {
            int added = ((used >> v) & 1) + ((repeated >> v) & 1) + (root == v);
            predicted[v] = base[v] + added;
            if (!predicted[v]) return;
            values |= std::uint64_t{1} << predicted[v];
            int degree = std::popcount(core[v]) + added + (root == v);
            if (degree < 2) return;
            if (degree == 2) need_leaf |= bit(v);
        }
        int diversity = std::popcount(values);
        if (diversity == target && !need_leaf) verify(count, root, -1, predicted);
        if (diversity + 1 == target) {
            for (int v = 0; v < h; ++v)
                if (!(need_leaf & ~bit(v))) verify(count, root, v, predicted);
        }
    }

    void place(int start, int count, Mask used, Mask repeated) {
        ++placements;
        add_leaves(count, used, repeated, -1);
        if (count == k) return;
        if (slack == 1 && !repeated)
            for (int v = 0; v < h; ++v)
                if (!(used & bit(v))) add_leaves(count, used, repeated, v);
        for (int i = start; i < optional_count; ++i) {
            Mask ends = optional[i], overlap = used & ends;
            if (overlap && (!slack || repeated || two(overlap))) continue;
            ears[count] = ends;
            place(i + 1, count + 1, used | ends, repeated | overlap);
        }
    }

public:
    explicit Check(int high) : h(high), k((h + 1) / 2), slack(2*k-h), target(2*k+1) {
        for (int n = h; n <= 3*k+1; ++n)
            for (Mask mask = 1; mask < bit(n); ++mask)
                if (std::popcount(mask) == k + 1) subsets[n].push_back(mask);
    }

    void process(const std::string& line) {
        core = decode(line, h);
        ++input;
        base = triangles(core, h);
        std::uint64_t possible = 3;
        for (int v = 0; v < h; ++v)
            possible |= ((std::uint64_t{1} << (2 + slack)) - 1) << base[v];
        if (std::popcount(possible) < target) { ++fewer_values; return; }
        // For orders 7,8 preserve the historical Python stage counters exactly.
        if (h >= 9 && !possible_distinct_high()) { ++cannot_match; return; }
        if (find_witness(core, h)) { ++core_witness; return; }
        core_code = line;
        Mask used = 0, repeated = 0;
        int count = 0;
        optional_count = 0;
        for (int v = 1; v < h; ++v) {
            for (int u = 0; u < v; ++u) {
                if (!(core[u] & bit(v))) continue;
                Mask ends = bit(u) | bit(v);
                if (core[u] & core[v]) {
                    optional[optional_count++] = ends;
                } else {
                    if (count == k) return;
                    Mask overlap = used & ends;
                    if (overlap && (!slack || repeated || two(overlap))) return;
                    ears[count++] = ends;
                    used |= ends;
                    repeated |= overlap;
                }
            }
        }
        place(0, count, used, repeated);
    }

    void report() const {
        std::cout << "{\"h\":" << h << ",\"target_t\":" << target
                  << ",\"input_cores\":" << input
                  << ",\"cores_pruned_by_triangle_values\":" << fewer_values
                  << ",\"cores_pruned_by_interval_matching\":" << cannot_match
                  << ",\"cores_pruned_by_existing_witness\":" << core_witness
                  << ",\"edge_placements\":" << placements
                  << ",\"decorations_with_target_t_and_valid_degrees\":" << valid
                  << ",\"passing_witnesses\":" << witnesses
                  << ",\"counterexamples\":0}\n";
    }
};

int main(int argc, char** argv) {
    try {
        if (argc < 2 || argc > 3) throw std::runtime_error("usage: check H [file.g6]");
        int h = std::stoi(argv[1]);
        if (h < 7 || h > 12) throw std::runtime_error("H must be from 7 through 12");
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        std::ifstream file;
        if (argc == 3) {
            file.open(argv[2]);
            if (!file) throw std::runtime_error("cannot open graph6 file");
        }
        auto& in = argc == 3 ? static_cast<std::istream&>(file) : std::cin;
        std::string line;
        Check checker(h);
        while (std::getline(in, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.starts_with(">>graph6<<")) line.erase(0, 10);
            if (!line.empty()) checker.process(line);
        }
        if (!in.eof() || in.bad()) throw std::runtime_error("graph6 stream error");
        checker.report();
        return 0;
    } catch (const std::exception& err) {
        std::cerr << "check failed: " << err.what() << '\n';
        return 1;
    }
}
