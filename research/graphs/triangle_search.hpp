#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Total = std::uint64_t;
static Mask bit(int i) { return Mask{1} << i; }
static int first(Mask m) { return std::countr_zero(m); }
static bool two(Mask m) { return m && (m & (m - 1)); }
static Mask full(int n) { return bit(n) - 1; }

struct Graph {
    int n = 0;
    std::array<Mask, 32> row{};
    std::array<int, 32> triangles{};

    // Adding a vertex only creates triangles consisting of it and a previous edge.
    void append(Mask neighbours) {
        if (n >= int(row.size()) || (neighbours & ~full(n)))
            throw std::runtime_error("invalid vertex addition");
        int twice = 0;
        for (Mask b = neighbours; b; b &= b - 1) {
            int v = first(b);
            int delta = std::popcount(row[v] & neighbours);
            triangles[v] += delta;
            twice += delta;
            row[v] |= bit(n);
        }
        triangles[n] = twice / 2;
        row[n++] = neighbours;
    }
};

static Graph decode(const std::string& code) {
    int n = code.at(0) - 63;
    if (n < 1 || n > 14 || code.size() != size_t(1 + (n*(n-1)/2 + 5)/6))
        throw std::runtime_error("bad graph6 line");
    Graph g;
    int pos = 0;
    for (int v = 0; v < n; ++v) {
        Mask neighbours = 0;
        for (int u = 0; u < v; ++u, ++pos) {
            int data = int(code.at(1 + pos/6)) - 63;
            if (data < 0 || data > 63) throw std::runtime_error("bad graph6 character");
            if (data & (32 >> (pos % 6))) neighbours |= bit(u);
        }
        g.append(neighbours);
    }
    return g;
}

static bool removable(const Graph& g, Mask s) {
    for (Mask b = s; b; b &= b - 1)
        if (!two(g.row[first(b)] & ~s)) return false;
    return true;
}

// Gosper's successor enumerates every fixed-cardinality subset in increasing order.
static Mask next_set(Mask s) {
    Mask low = s & (~s + 1u), high = s + low;
    return high | (((high ^ s) >> 2) / low);
}

static bool has_set(const Graph& g, int k) {
    for (Mask s = full(k); s < bit(g.n); s = next_set(s)) {
        if (!removable(g,s)) continue;
        for (int v = 0; v < g.n; ++v) {
            if (!(s & bit(v))) continue;
            int count = 0;
            for (int w = 0; w < g.n; ++w)
                if (!(s & bit(w)) && (g.row[v] & bit(w))) ++count;
            if (count < 2) throw std::logic_error("witness replay failed");
        }
        return true;
    }
    return false;
}

struct Family {
    bool exists = false;
    Mask intersection;
    std::array<Mask, 32> compatible{};

    Family(const Graph& g, int k) : intersection(full(g.n)) {
        // Compatible neighbours cannot both be retained by any size-k witness.
        for (int i = 0; i < g.n; ++i) compatible[i] = full(g.n) ^ bit(i);
        for (Mask s = full(k); s < bit(g.n); s = next_set(s)) {
            if (!removable(g,s)) continue;
            exists = true;
            intersection &= s;
            for (Mask keep = full(g.n) ^ s; keep; keep &= keep-1)
                compatible[first(keep)] &= s;
        }
    }

    bool permits(Mask a) const {
        for (Mask b = a; b; b &= b-1) {
            int i = first(b);
            if ((b ^ bit(i)) & ~compatible[i]) return false;
        }
        return true;
    }

    void cliques(Mask chosen, Mask available, std::vector<Mask>& out) const {
        out.push_back(chosen);
        while (available) {
            int i = first(available);
            available &= available-1;
            cliques(chosen | bit(i), available & compatible[i], out);
        }
    }
};

struct Piece { Mask a, b; bool pair; };
static Graph extend(Graph g, Piece p) {
    g.append(p.a);
    if (p.pair) g.append(p.b | bit(g.n-1));
    return g;
}
