/* Enumerate the attachments first and then every labelled small-side edge set.
   This independent search needs only the C++ standard library. */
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
using Counts = std::array<std::uint64_t, 36>;
int count(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int bit(int i) { return 1 << i; }

Rows graph_from_code(int n, int code) {
    Rows rows{};
    for (int i = 0, k = 0; i < n; ++i) {
        for (int j = 0; j < i; ++j, ++k) {
            if (code & bit(k)) {
                rows[i] |= bit(j);
                rows[j] |= bit(i);
            }
        }
    }
    return rows;
}

struct Side {
    int code;
    unsigned degrees;  // degree plus eight in each four-bit digit
};

struct Census {
    int d, n;  // A has d vertices, B has n, plus the root
    int low, high;
    std::array<std::vector<Side>, 22> sides;
    std::array<std::ofstream, 36> output;
    Counts tested{}, survivors{};
    std::vector<int> allowed;
    std::vector<std::vector<int>> symmetries;
    int a_edges = 0;
    Rows a{}, contacts{};

    Census(int degree, const std::string& prefix, int first, int last)
        : d(degree), n(11 - degree), low(first), high(last) {
        for (int m = low; m <= high; ++m) {
            output[m].open(prefix + "-" + std::to_string(d) + "-" + std::to_string(m) + ".txt");
            if (!output[m]) throw std::runtime_error("cannot create output");
        }
        int side_edges = n * (n - 1) / 2;
        for (int code = 0; code < bit(side_edges); ++code) {
            Rows rows = graph_from_code(n, code);
            unsigned degrees = 0;
            for (int i = 0; i < n; ++i) degrees |= (8u + count(rows[i])) << (4*i);
            sides[count(code)].push_back({code, degrees});
        }
    }

    bool canonical_small_side(int code) {
        std::vector<int> perm;
        for (int i = 0; i < d; ++i) perm.push_back(i);
        symmetries.clear();
        do {
            int image = 0;
            for (int i = 0, k = 0; i < d; ++i)
                for (int j = 0; j < i; ++j, ++k)
                    if (a[perm[i]] & bit(perm[j])) image |= bit(k);
            if (image < code) return false;
            if (image == code) symmetries.push_back(perm);
        } while (std::next_permutation(perm.begin(), perm.end()));
        return true;
    }

    void verify(int m, int code) {
        Rows j{}, f{};
        Rows b = graph_from_code(n, code);
        f[0] = (bit(d) - 1) << 1;
        for (int i = 0; i < d; ++i) f[1+i] = 1 | (a[i] << 1);
        for (int i = 0; i < n; ++i) {
            f[1+d+i] = (b[i] << (1+d)) | (contacts[i] << 1);
            for (int k = 0; k < d; ++k)
                if (contacts[i] & bit(k)) f[1+k] |= bit(1+d+i);
        }
        for (int i = 0; i < 12; ++i) {
            j[i] = 4095 ^ bit(i) ^ f[i];
            if (!j[i] || count(j[i]) > 7) return;
        }
        for (int i = 0; i < 12; ++i) {
            for (int k = 0; k < i; ++k) {
                if (count(j[i] & j[k]) >= 7) return;
                for (int l = 0; l < k; ++l) {
                    // The root apex and these three would allow nine deletions
                    // exactly when their closed neighbourhoods cover J.
                    if ((j[i] | j[k] | j[l] | bit(i) | bit(k) | bit(l)) == 4095) return;
                }
            }
        }
        for (int x = 0; x < 12; ++x)
            for (int y = 0; y < x; ++y)
                for (int z = 0; z < y; ++z)
                    for (int w = 0; w < z; ++w) {
                        int keep = bit(x) | bit(y) | bit(z) | bit(w);
                        bool blocks = false;
                        for (int u = 0; u < 12; ++u)
                            if (!(keep & bit(u)) && count(j[u] & keep) < 2) { blocks = true; break; }
                        if (!blocks) return;
                    }
        ++survivors[m];
        for (int mask : j) output[m] << mask << ' ';
        output[m] << '\n';
    }

    void complete(int cost) {
        for (int u = 0; u < d; ++u) {
            int degree = 1 + count(a[u]);
            for (int v = 0; v < n; ++v) degree += bool(contacts[v] & bit(u));
            if (degree < d || degree == 11) return;
        }
        for (const auto& perm : symmetries) {
            Rows image{};
            for (int j = 0; j < n; ++j)
                for (int k = 0; k < d; ++k)
                    if (contacts[j] & bit(perm[k])) image[j] |= bit(k);
            std::sort(image.begin(), image.begin() + n);
            if (image < contacts) return;
        }
        unsigned demand = 0, high_bits = 0;
        int total_demand = 0;
        for (int v = 0; v < n; ++v) {
            unsigned need = d - count(contacts[v]);
            demand |= need << (4*v);
            high_bits |= 8u << (4*v);
            total_demand += need;
        }
        for (int m = low; m <= high; ++m) {
            int edges = 66 - m - d - a_edges - cost;
            if (2*edges < total_demand || edges > n*(n-1)/2) continue;
            for (const auto& side : sides[edges]) {
                // Each digit started at least eight, so no borrow crosses a nibble.
                if (((side.degrees - demand) & high_bits) != high_bits) continue;
                ++tested[m];
                verify(m, side.code);
            }
        }
    }

    void select_contacts(int i, int low, int cost) {
        if (i == n) { complete(cost); return; }
        for (int k = low; k < static_cast<int>(allowed.size()); ++k) {
            int mask = allowed[k];
            bool intersects = true;
            for (int j = 0; j < i; ++j) if (!(mask & contacts[j])) intersects = false;
            if (!intersects) continue;
            contacts[i] = mask;
            select_contacts(i+1, k, cost+count(mask));
        }
    }

    void run() {
        for (int code = 0; code < bit(d*(d-1)/2); ++code) {
            a = graph_from_code(d, code);
            bool ok = true;
            for (int i = 0; i < d; ++i)
                for (int j = 0; j < i; ++j) if (!(a[i] & a[j])) ok = false;
            if (!ok || !canonical_small_side(code)) continue;
            a_edges = count(code);
            allowed.clear();
            for (int mask = 1; mask < bit(d); ++mask) {
                bool covers = true;
                for (int i = 0; i < d; ++i) if (!(a[i] & mask)) covers = false;
                if (covers) allowed.push_back(mask);
            }
            select_contacts(0, 0, 0);
        }
        for (int m = low; m <= high; ++m)
            std::cout << d << ' ' << m << ' ' << tested[m] << ' ' << survivors[m] << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) throw std::runtime_error("expected output prefix and optional M");
    int first = argc == 3 ? std::stoi(argv[2]) : 31;
    int last = argc == 3 ? first : 35;
    if (first < 29 || first > 35) throw std::runtime_error("M outside 29..35");
    for (int d : {4, 5}) Census(d, argv[1], first, last).run();
}
