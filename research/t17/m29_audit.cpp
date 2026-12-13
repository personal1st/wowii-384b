// Recount the exterior obstruction at M=29 with successively lower label thresholds.
// Input: decimal complement codes on stdin. Pass 10 or 11 as the only argument.
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Code = std::uint64_t;
using Witnesses = std::bitset<792>;  // binom(12, 5)
using std::vector;

unsigned bit(int i) { return 1u << i; }
int count(unsigned s) { return std::popcount(s); }

struct Component {
    unsigned a, b, labels;
    Witnesses hits;
};

struct Audit {
    int q;
    unsigned base, cone;
    std::array<unsigned, 12> rows{};
    vector<unsigned> eight, seven;
    vector<Component> components;

    Audit(int order, Code code) : q(order), base(bit(q)-1), cone(bit(q+1)-1) {
        if ((code >> (q*(q-1)/2)) || std::popcount(code) != q*(q-1)/2 - 29)
            throw std::runtime_error("malformed complement");
        rows[q] = base;
        for (int i = q-1; i >= 0; --i) {
            rows[i] |= bit(q);
            for (int j = i-1; j >= 0; --j) {
                if (!(code & 1)) {
                    rows[i] |= bit(j);
                    rows[j] |= bit(i);
                }
                code >>= 1;
            }
        }
    }

    int internal(unsigned mask) const {
        int total = 0;
        while (mask) {
            int i = std::countr_zero(mask);
            mask &= mask-1;
            total += count(mask & rows[i]);
        }
        return total;
    }

    bool supports(unsigned keep) const {
        for (unsigned s = cone ^ keep; s; s &= s-1)
            if (count(keep & rows[std::countr_zero(s)]) < 2) return false;
        return true;
    }

    // All edges touching this vertex must occur in triangles. Only a common
    // contact of two matched vertices can use the partner for this test.
    bool triangular(unsigned a, unsigned partner) const {
        for (unsigned s = a & ~partner; s; s &= s-1)
            if (!(a & rows[std::countr_zero(s)])) return false;
        return true;
    }

    void contacts() {
        std::array<unsigned, 11> blocked{};
        unsigned covered = 0;
        for (unsigned k : eight) {
            covered |= k;
            for (unsigned s = k & base; s; s &= s-1) {
                int u = std::countr_zero(s);
                blocked[u] |= k ^ bit(u);
            }
        }
        for (int u = 0; u < q; ++u)
            for (int v = 0; v < q; ++v)
                if (u != v && count(rows[u] & rows[v]) == 7) blocked[u] |= bit(v);

        vector<unsigned> endpoints;
        for (unsigned a = 1; a <= base; ++a) {
            if (count(a) > 7) continue;
            bool good = true;
            for (unsigned s = a; s; s &= s-1)
                if (a & blocked[std::countr_zero(s)]) { good = false; break; }
            if (!good) continue;
            if (triangular(a, 0)) components.push_back({a, 0, bit(internal(a)), {}});
            if (!(a & covered)) endpoints.push_back(a);
        }
        for (unsigned a : endpoints) for (unsigned b : endpoints) {
            if (a >= b || !(a & b) || !triangular(a, b) || !triangular(b, a)) continue;
            int t = internal(a) + count(a & b), u = internal(b) + count(a & b);
            if (t != u) components.push_back({a, b, bit(t) | bit(u), {}});
        }
    }

    // Only components containing high labels need be chosen. Their other
    // labels must still be distinct. No two can hit the same retained set.
    bool possible(std::size_t from, int need, unsigned high, unsigned used,
                  const Witnesses& taken) const {
        for (std::size_t i = from; i < components.size(); ++i) {
            const auto& c = components[i];
            if (!(c.labels & high) || (c.labels & used) || (c.hits & taken).any()) continue;
            int left = need - count(c.labels & high);
            if (left <= 0 || possible(i+1, left, high, used | c.labels, taken | c.hits))
                return true;
        }
        return false;
    }

    int run() {
        for (int i = 0; i < q; ++i) {
            if (!(base & rows[i])) return -1;
            for (int j = i+1; j <= q; ++j)
                if (count(rows[i] & rows[j]) >= 8) return -1;
        }
        for (unsigned k = 1; k <= cone; ++k) {
            int removed = q+1-count(k);
            if (removed < 7 || removed > 9 || !supports(k)) continue;
            if (removed == 9) return -1;
            (removed == 8 ? eight : seven).push_back(k);
        }
        if (eight.empty()) throw std::runtime_error("no eight-deletion witness");
        contacts();
        unsigned labels = 0;
        for (const auto& c : components) labels |= c.labels;
        int outside = 15-q;
        if (count(labels) < outside) return 0;
        for (auto& c : components) {
            for (std::size_t i = 0; i < seven.size(); ++i) {
                unsigned k = seven[i];
                if (count(k & c.a) >= 2 && count(k & c.b) >= 2) {
                    c.labels = 0; // This edge alone gives nine deletions.
                    break;
                }
                if (c.b ? (k & (c.a | c.b)) != 0 : count(k & c.a) >= 2)
                    c.hits.set(i);
            }
        }
        for (int r = 2; r <= 3; ++r) {
            unsigned high = ~(bit(outside+1-r)-1);
            if (!possible(0, r, high, 0, {})) return r;
        }
        throw std::runtime_error("three large exterior counts survived");
    }
};

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected order 10 or 11");
    int q = std::stoi(argv[1]);
    if (q != 10 && q != 11) throw std::runtime_error("bad order");
    std::array<unsigned, 4> stats{};
    unsigned inputs = 0, local = 0;
    Code code, previous = 0;
    while (std::cin >> code) {
        if (code <= previous) throw std::runtime_error("unsorted codes");
        previous = code;
        ++inputs;
        int result = Audit(q, code).run();
        if (result < 0) ++local;
        else ++stats.at(result);
    }
    if (!std::cin.eof() || inputs != (q == 10 ? 78014u : 709771u))
        throw std::runtime_error("incomplete input");
    if (q == 10 && (local != 6164 || stats != std::array<unsigned, 4>{23738, 0, 47676, 436}))
        throw std::runtime_error("order-ten counts differ");
    if (q == 11 && (local != 0 || stats != std::array<unsigned, 4>{637193, 0, 70855, 1723}))
        throw std::runtime_error("order-eleven counts differ");
    std::cout << "q=" << q << " inputs=" << inputs << " local=" << local
              << " insufficient=" << stats[0];
    for (int r = 2; r <= 3; ++r) std::cout << " r" << r << "=" << stats[r];
    std::cout << '\n';
}
