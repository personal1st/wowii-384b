#pragma once
#include "../graphs/triangle_search.hpp"
#include <map>

// Keep a fixed subset of the cone and all exterior vertices outside I.
// Each member of I still needs 0, 1, or 2 cone neighbours. If at least h
// members qualify for some valid h-point cone set, nine deletions follow.
namespace exterior_capacity {
struct Family {
    int h, count = 0;
    std::array<std::array<int,256>,3> hits{};
    std::map<std::array<int,3>,std::array<int,8>> cheapest;
};

class Cone {
    int maximum;
    std::array<int,256> edges{};
    std::array<bool,256> possible{};
    std::vector<Family> families;

    const std::array<int,8>& costs(Family& f, const std::array<int,3>& type) {
        auto [it, fresh] = f.cheapest.try_emplace(type);
        if (!fresh) return it->second;
        auto [degree, base, need] = type;
        std::vector<int> by_label(maximum - 1, 10000);
        for (Mask a = 0; a < 256; ++a) {
            int n = std::popcount(a);
            if (!possible[a] || n + degree < 2) continue;
            int lo = base + edges[a];
            int hi = std::min(maximum-1, lo + degree*n);
            for (int t = std::max(1,lo); t <= hi; ++t)
                by_label[t-1] = std::min(by_label[t-1], f.hits[need][a]);
        }
        std::sort(by_label.begin(), by_label.end());
        auto& sums = it->second;
        for (int r = 1; r <= 7; ++r) sums[r] = sums[r-1] + by_label[r-1];
        return sums;
    }

public:
    explicit Cone(Graph j) {
        if (j.n != 8) throw std::invalid_argument("expected eight cone neighbours");
        j.append(255);
        maximum = j.triangles[8];
        if (maximum < 9) throw std::invalid_argument("at least eight distinct smaller labels needed");
        for (Mask a = 0; a < 256; ++a) {
            auto copy = j;
            copy.append(a);
            edges[a] = copy.triangles[9];
            auto counts = copy.triangles;
            std::sort(counts.begin(), counts.begin()+8);
            possible[a] = true;
            for (int i = 0; i < 8; ++i)
                if (counts[i] > maximum-8+i) possible[a] = false;
        }
        for (int h : {4,5,3,6,2}) {
            for (int apex : {0,1}) {
                Family f{h};
                for (Mask k = 0; k < 512; ++k) {
                    if (std::popcount(k) != h || int(k>>8) != apex) continue;
                    if (!removable(j, 511 ^ k)) continue;
                    ++f.count;
                    for (Mask a = 0; a < 256; ++a) {
                        int hits = std::popcount(a & k);
                        ++f.hits[0][a];
                        f.hits[1][a] += hits >= 1;
                        f.hits[2][a] += hits >= 2;
                    }
                }
                if (f.count) families.push_back(std::move(f));
            }
        }
    }

    bool excludes(const Graph& w) {
        if (w.n != 7) throw std::invalid_argument("expected seven exterior vertices");
        for (auto& f : families) {
            const int budget = (f.h-1)*f.count;
            std::array<std::array<const std::array<int,8>*,3>,7> lookup{};
            for (int x=0; x<7; ++x)
                for (int need=0; need<=2; ++need)
                    lookup[x][need] = &costs(f,{std::popcount(w.row[x]),w.triangles[x],need});
            for (Mask i=1; i<128; ++i) {
                if (std::popcount(i) < f.h) continue;
                std::array<const std::array<int,8>*,7> groups{};
                std::array<int,7> sizes{};
                int used=0, lower=0;
                for (Mask rest=i; rest; rest &= rest-1) {
                    int x=first(rest);
                    int need=std::max(0, 2-std::popcount(w.row[x] & ~i));
                    const auto* group=lookup[x][need];
                    int k=0;
                    while (k<used && groups[k]!=group) ++k;
                    if (k==used) groups[used++]=group;
                    ++sizes[k];
                }
                for (int k=0; k<used; ++k) lower+=(*groups[k])[sizes[k]];
                if (lower > budget) return true;
            }
        }
        return false;
    }
};
} // namespace exterior_capacity
