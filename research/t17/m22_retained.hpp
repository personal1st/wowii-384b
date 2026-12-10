#pragma once

#include "../graphs/triangle_search.hpp"

// Independent deletion oracle for the reduced 16-point graph. A bit names a
// seven-element retained set, in decreasing numerical order. For every
// possible neighbourhood, precompute which retained sets hit it at least
// twice. Every successful query replays its witness on the actual edge rows.
class RetainedSeven {
    using Word = std::uint64_t;
    static constexpr int vertices = 16;
    static constexpr int blocks = (11440 + 63) / 64;
    using Column = std::array<Word, blocks>;
    std::array<Column, vertices> contains{};
    std::vector<Column> twice;
    std::vector<Mask> retained;

public:
    RetainedSeven(int order, int deletion_size) : twice(1 << vertices) {
        if (order != vertices || deletion_size != 9)
            throw std::invalid_argument("expected 16 vertices and 9 deletions");
        for (int m = (1 << vertices) - 1; m >= 0; --m) {
            if (std::popcount(unsigned(m)) != 7) continue;
            auto index = retained.size();
            retained.push_back(m);
            for (int v = 0; v < vertices; ++v)
                if (m & (1 << v)) contains[v][index/64] |= Word{1} << (index%64);
        }
        if (retained.size() != 11440) throw std::logic_error("wrong retained-set count");

        std::vector<Column> once(1 << vertices);
        for (unsigned m = 1; m < (1 << vertices); ++m) {
            unsigned prev = m & (m-1);
            int v = std::countr_zero(m);
            for (int b = 0; b < blocks; ++b) {
                once[m][b] = once[prev][b] | contains[v][b];
                twice[m][b] = twice[prev][b] | (once[prev][b] & contains[v][b]);
            }
        }
    }

    bool has(const Graph& g) const {
        if (g.n != vertices) throw std::logic_error("wrong graph order");
        std::array<const Column*,vertices> target;
        for (int v = 0; v < vertices; ++v) target[v] = &twice.at(g.row[v]);
        for (int b = 0; b < blocks; ++b) {
            Word good = ~Word{0};
            for (int v = 0; v < vertices && good; ++v)
                good &= contains[v][b] | (*target[v])[b];
            if (!good) continue;
            Mask keep = retained.at(64*b + std::countr_zero(good));
            for (int v = 0; v < vertices; ++v) {
                if ((keep >> v) & 1) continue;
                int neighbours = 0;
                for (int u = 0; u < vertices; ++u)
                    if (((keep >> u) & 1) && ((g.row[v] >> u) & 1)) ++neighbours;
                if (neighbours < 2) throw std::logic_error("invalid nine-point witness");
            }
            return true;
        }
        return false;
    }
};
