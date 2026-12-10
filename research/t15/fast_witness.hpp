#pragma once
#include "../graphs/triangle_search.hpp"
#include <memory>

// One bit represents one size-r deletion set S. For a vertex v the bit is
// allowed exactly when v is retained or N(v) contains two retained vertices.
// Intersecting the allowed bits over all vertices gives exactly the witnesses.
namespace fast_witness {
using Word = std::uint64_t;
constexpr int max_order = 16;
constexpr int max_size = 8;
constexpr int max_blocks = (12870 + 63) / 64;  // C(16,8)

inline bool supports(int n, int r) {
    return n <= max_order && r >= 1 && r <= max_size && r <= n;
}

struct Half {
    std::vector<Word> once, twice;

    void init(int length, int offset, int blocks, const std::vector<Word>& kept) {
        const int size = (1 << length) * blocks;
        once.resize(size);
        twice.resize(size);
        for (Mask s = 1; s < bit(length); ++s) {
            int prev = (s & (s - 1)) * blocks;
            int vertex = (offset + first(s)) * blocks;
            int dest = s * blocks;
            for (int b = 0; b < blocks; ++b) {
                once[dest+b] = once[prev+b] | kept[vertex+b];
                twice[dest+b] = twice[prev+b] | (once[prev+b] & kept[vertex+b]);
            }
        }
    }
};

struct RowTest {
    const Word *kept, *low_one, *high_one, *low_two, *high_two;
    Word operator()(int b) const {
        return kept[b] | low_two[b] | high_two[b] | (low_one[b] & high_one[b]);
    }
};

class Table {
    int order, split, blocks;
    std::vector<Mask> masks;
    std::vector<Word> kept;
    Half low, high;

    std::array<RowTest,max_order> rows(const Graph& g) const {
        std::array<RowTest,max_order> tests{};
        for (int v = 0; v < order; ++v) {
            int lo = (g.row[v] & full(split)) * blocks;
            int hi = (g.row[v] >> split) * blocks;
            tests[v] = {kept.data()+v*blocks, low.once.data()+lo, high.once.data()+hi,
                        low.twice.data()+lo, high.twice.data()+hi};
        }
        return tests;
    }

    Word passed(const std::array<RowTest,max_order>& tests, int b) const {
        Word valid = ~Word{0};
        for (int v = 0; v < order && valid; ++v) valid &= tests[v](b);
        // Each input column has zero padding, as does every RowTest.
        return valid;
    }

public:
    Table(int n, int r) : order(n), split(n/2) {
        for (Mask s = full(r); s < bit(n); s = next_set(s)) masks.push_back(s);
        blocks = int((masks.size()+63)/64);
        kept.resize(n*blocks);
        for (size_t i = 0; i < masks.size(); ++i) {
            for (Mask rem = full(n) ^ masks[i]; rem; rem &= rem-1)
                kept[first(rem)*blocks+i/64] |= Word{1} << (i%64);
        }
        // At most two half-order mask tables, rather than a table for all
        // 2^n neighbour sets. A pair may lie on one side or cross the halves.
        low.init(split,0,blocks,kept);
        high.init(n-split,split,blocks,kept);
    }

    bool has(const Graph& g) const {
        auto tests = rows(g);
        for (int b = 0; b < blocks; ++b)
            if (passed(tests,b)) return true;
        return false;
    }

    std::array<RowTest,max_order> vertex_tests(const Graph& g) const { return rows(g); }
    int block_count() const { return blocks; }
    Mask deletion_at(int index) const { return masks.at(index); }

    template<size_t N>
    void describe(const Graph& g, Mask domain, bool& exists, Mask& common,
                  std::array<Mask,N>& allowed) const {
        auto tests = rows(g);
        std::array<Word,max_blocks> good;
        int count = 0;
        for (int b = 0; b < blocks; ++b) {
            good[b] = passed(tests,b);
            count += std::popcount(good[b]);
        }
        exists = count != 0;
        common = domain;
        for (int v = 0; v < order; ++v) allowed[v] = domain & ~bit(v);
        if (count <= order*3) {
            for (int b = 0; b < blocks; ++b) {
                for (Word w = good[b]; w; w &= w-1) {
                    Mask s = masks[b*64 + std::countr_zero(w)];
                    common &= s;
                    for (Mask t = domain & ~s; t; t &= t-1) allowed[first(t)] &= s;
                }
            }
            return;
        }
        for (Mask t = domain; t; t &= t-1) {
            int v = first(t);
            std::array<Word,max_blocks> with_v;
            Word any = 0;
            for (int b = 0; b < blocks; ++b) {
                with_v[b] = good[b] & kept[v*blocks+b];
                any |= with_v[b];
            }
            if (!any) continue;
            common &= ~bit(v);
            for (Mask u = t & (t-1); u; u &= u-1) {
                int j = first(u);
                const Word* col = kept.data()+j*blocks;
                for (int b = 0; b < blocks; ++b) if (with_v[b] & col[b]) {
                    allowed[v] &= ~bit(j);
                    allowed[j] &= ~bit(v);
                    break;
                }
            }
        }
    }
};

inline const Table& table(int n, int r) {
    static thread_local std::array<std::array<std::unique_ptr<Table>,max_size+1>,max_order+1> cache;
    auto& p = cache.at(n).at(r);
    if (!p) p = std::make_unique<Table>(n,r);
    return *p;
}
}  // namespace fast_witness
