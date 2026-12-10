#pragma once
#include "../graphs/triangle_search.hpp"
#include <unordered_map>
#include <utility>

// Isolated vertices and edge components independently supply exterior deletions
// when the same retained cone vertices already dominate the rest of the cone.
namespace matching_average {
constexpr int inf = 100000;

struct Result {
    int retained_size = 4, family_size = 0;
    int minimum = inf;
    bool excludes() const { return minimum > (retained_size - 1) * family_size; }
};

struct Option {
    Mask labels;
    int score, overlap;
};
using HitTable = std::array<std::array<uint64_t,2>,256>;

// For the path a-c-b, at least one deletion (c) is always possible. Two
// are possible if both leaves can use c, or one leaf can be deleted together
// with c. All three need two contacts each in the retained cone set.
inline std::vector<Option> path_options(int top, int family_size, const std::array<int,256>& induced,
                                        const HitTable& once, const HitTable& twice) {
    std::unordered_map<Mask,int> best;
    for (Mask c=0; c<256; ++c) for (Mask a=0; a<256; ++a) {
        int ca=std::popcount(c&a), ta=induced[a]+ca;
        if (ta < 1 || ta > top || induced[c]+ca > top) continue;
        for (Mask b=0; b<a; ++b) {
            int cb=std::popcount(c&b), tb=induced[b]+cb, tc=induced[c]+ca+cb;
            if (tb<1 || tb>top || tc<1 || tc>top || ta==tb || ta==tc || tb==tc) continue;
            int score = family_size;
            for (int w=0; w<2; ++w) {
                score += std::popcount((once[a][w]&once[b][w]) |
                                       (once[c][w]&(twice[a][w]|twice[b][w])));
                score += std::popcount(twice[a][w]&twice[b][w]&twice[c][w]);
            }
            Mask key = bit(ta-1)|bit(tb-1)|bit(tc-1)|(Mask(ca+cb) << top);
            auto [it, inserted] = best.emplace(key,score);
            if (!inserted) it->second = std::min(it->second,score);
        }
    }
    std::vector<Option> options;
    for (auto [key,score] : best) options.push_back({key&full(top),score,int(key >> top)});
    return options;
}

// With exterior label sum S and summed overlaps d on matching edges, the
// full graph has T(cone) + S - d triangles. The omitted one or two labels
// must leave eight feasible labels on the cone neighbours.
inline bool fits_triangle_sum(Mask exterior, int overlap, int top, int cone_triangles,
                              const std::array<int,8>& base) {
    int target = 3*(cone_triangles-overlap) - (top+1);
    for (Mask m = exterior; m; m &= m-1) target += 2*(first(m)+1);
    Mask available = full(top) ^ exterior;
    for (Mask inner = available; inner; inner = (inner-1)&available) {
        if (std::popcount(inner) != 8) continue;
        int sum = 0, index = 0;
        bool fits = true;
        for (Mask m = inner; m; m &= m-1) {
            int label = first(m)+1;
            sum += label;
            if (base[index++] > label) fits = false;
        }
        if (fits && sum == target) return true;
    }
    return false;
}

inline int constrained_minimum(const Graph& cone, int edge_count, int isolate_count, int star_leaves,
                               const std::vector<Option>& edge, const std::vector<Option>& single,
                               const std::vector<Option>& leaf, Mask centre_costs, int limit,
                               const std::vector<Option>* whole_path) {
    const int top = cone.triangles[8]-1;
    int cone_triangles = 0;
    for (int i=0; i<9; ++i) cone_triangles += cone.triangles[i];
    cone_triangles /= 3;
    std::array<int,8> base;
    std::copy_n(cone.triangles.begin(), 8, base.begin());
    std::sort(base.begin(), base.end());
    std::unordered_map<Mask,int> costs{{0,0}}, next;
    for (int i=0; i<edge_count+isolate_count+(whole_path ? 1 : star_leaves); ++i) {
        bool is_leaf = !whole_path && i >= edge_count+isolate_count;
        const auto& options = i < edge_count ? edge :
                              i < edge_count+isolate_count ? single : (is_leaf ? leaf : *whole_path);
        for (auto [used, old] : costs)
            for (auto option : options) {
                if ((used & option.labels) || old+option.score > limit) continue;
                Mask key = (used | option.labels) + (Mask(option.overlap) << top);
                // Six bits hold the sum on all exterior edges; keep the star
                // portion separately to recover its centre's omitted label.
                if (is_leaf) key += Mask(option.overlap) << (top+6);
                auto [it, inserted] = next.emplace(key,old+option.score);
                if (!inserted) it->second = std::min(it->second,old+option.score);
            }
        costs.swap(next);
        next.clear();
    }
    int result = inf;
    for (auto [key, value] : costs) {
        Mask used = key & full(top);
        int overlap = int((key >> top) & 63);
        if (!star_leaves || whole_path) {
            if (fits_triangle_sum(used,overlap,top,cone_triangles,base)) result = std::min(result,value);
            continue;
        }
        for (Mask choices = centre_costs; choices; choices &= choices-1) {
            int label = first(choices) + int(key >> (top+6));
            if (label < 1 || label > top || (used & bit(label-1))) continue;
            if (fits_triangle_sum(used|bit(label-1),overlap,top,cone_triangles,base)) {
                result = std::min(result,value);
                break;
            }
        }
    }
    return result; // inf means no admissible state at or below the threshold.
}

inline Result evaluate_components(const Graph& j, int edge_count, int isolate_count, int star_leaves,
                                  int retained_size, bool conserve=false, bool whole_path=false) {
    if (j.n != 8 || edge_count < 0 || isolate_count < 0 || star_leaves < 0 ||
        2*edge_count+isolate_count+star_leaves > 7 || (retained_size != 4 && retained_size != 5))
        throw std::invalid_argument("unsupported cone or exterior components");
    int covered = 2*edge_count + isolate_count + star_leaves + (star_leaves > 0);
    if ((conserve && covered != 7) || (whole_path && (!conserve || star_leaves != 2)))
        throw std::invalid_argument("invalid exterior centre or incomplete triangle-sum data");
    Graph cone = j;
    cone.append(full(8));
    int top = cone.triangles[8] - 1;
    if (top < 1 || top > 17)
        throw std::invalid_argument("matching cost table supports centre counts at most 18");
    HitTable once_bits{}, twice{};
    std::array<int, 256> once{}, induced{};
    Result answer;
    answer.retained_size = retained_size;
    for (Mask h = full(retained_size); h < bit(8); h = next_set(h)) {
        if (!removable(cone, full(9) ^ h)) continue;
        int index = answer.family_size++;
        for (Mask a = 0; a < 256; ++a) {
            int kept = std::popcount(a & h);
            once[a] += kept > 0;
            if (whole_path && kept > 0) once_bits[a][index / 64] |= uint64_t{1} << (index % 64);
            if (kept >= 2) twice[a][index / 64] |= uint64_t{1} << (index % 64);
        }
    }
    for (Mask a = 1; a < 256; ++a) {
        Mask rest = a & (a - 1);
        induced[a] = induced[rest] + std::popcount(j.row[first(a)] & rest);
    }
    std::array<int, 18> singles;
    std::array<std::array<int,9>,18> leaves;
    std::array<std::array<std::array<int,9>,18>,18> pairs;
    singles.fill(inf);
    for (auto& cell : leaves) cell.fill(inf);
    for (auto& row : pairs) for (auto& cell : row) cell.fill(inf);
    Mask centre_costs = 0;
    for (Mask a = 0; a < 256; ++a) {
        int t = induced[a];
        if (t <= top) centre_costs |= bit(t);
        if (1 <= t && t <= top)
            singles[t] = std::min(singles[t], std::popcount(twice[a][0]) + std::popcount(twice[a][1]));
        // A star leaf sees its permanently retained centre. Its triangle count
        // is t plus the unknown overlap with the centre's contact mask.
        if (star_leaves) {
            for (int d=0; d<=std::popcount(a); ++d) if (t+d >= 1 && t+d <= top) {
                int& cell = leaves[t+d][conserve ? d : 0];
                cell = std::min(cell,once[a]);
            }
        }
        for (Mask b = 0; b < a; ++b) {
            int common = std::popcount(a & b);
            int x = t + common, y = induced[b] + common;
            if (x == y || std::min(x,y) < 1 || std::max(x,y) > top) continue;
            if (x > y) std::swap(x,y);
            int score = once[a | b] + std::popcount(twice[a][0] & twice[b][0])
                        + std::popcount(twice[a][1] & twice[b][1]);
            int& cell = pairs[x][y][conserve ? common : 0];
            cell = std::min(cell, score);
        }
    }
    std::vector<Option> singleton, edge, leaf;
    for (int x = 1; x <= top; ++x) {
        if (singles[x] < inf) singleton.push_back({bit(x-1), singles[x], 0});
        for (int d=0; d<=(conserve ? 8 : 0); ++d)
            if (leaves[x][d] < inf) leaf.push_back({bit(x-1), leaves[x][d], d});
        for (int y = x+1; y <= top; ++y)
            for (int d=0; d<=(conserve ? 8 : 0); ++d)
                if (pairs[x][y][d] < inf) edge.push_back({bit(x-1)|bit(y-1), pairs[x][y][d], d});
    }
    if (conserve) {
        std::vector<Option> path;
        if (whole_path) path = path_options(top,answer.family_size,induced,once_bits,twice);
        answer.minimum = constrained_minimum(cone,edge_count,isolate_count,star_leaves,edge,singleton,leaf,
                                             centre_costs,(retained_size-1)*answer.family_size,whole_path ? &path : nullptr);
        return answer;
    }
    std::vector<int> costs(bit(top), inf), next(bit(top), inf);
    std::vector<Mask> present{0}, future;
    costs[0] = 0;
    for (int i = 0; i < edge_count+isolate_count+star_leaves; ++i) {
        const auto& options = i < edge_count ? edge : (i < edge_count+isolate_count ? singleton : leaf);
        for (Mask used : present)
            for (const auto& [labels, value, overlap] : options) {
                if (used & labels) continue;
                int& cell = next[used | labels];
                if (cell == inf) future.push_back(used | labels);
                cell = std::min(cell, costs[used] + value);
            }
        for (Mask used : present) costs[used] = inf;
        present.swap(future);
        future.clear();
        costs.swap(next);
    }
    for (Mask used : present) answer.minimum = std::min(answer.minimum, costs[used]);
    return answer;
}

inline Result evaluate(const Graph& j, int edge_count, int retained_size=4, bool conserve=false) {
    return evaluate_components(j,edge_count,7-2*edge_count,0,retained_size,conserve);
}

inline bool excludes(const Graph& j, const Graph& w) {
    if (j.n != 8 || w.n != 7) return false;
    int count = 0, centre = -1;
    for (int v = 0; v < w.n; ++v) {
        if (two(w.row[v])) {
            if (centre >= 0) return false;
            centre = v;
        }
        count += std::popcount(w.row[v]);
    }
    int maximum = 0;
    for (int i = 0; i < j.n; ++i) maximum += std::popcount(j.row[i] & full(i));
    if (maximum != 17 && maximum != 18) return false;
    if (centre >= 0) {
        int leaves = std::popcount(w.row[centre]), edges = count/2-leaves;
        int isolates = 6-leaves-2*edges;
        if (isolates || !((leaves==2 && edges==2) || (leaves==4 && edges==1))) return false;
        return evaluate_components(j,edges,isolates,leaves,4).excludes()
            || evaluate_components(j,edges,isolates,leaves,5).excludes()
            || evaluate_components(j,edges,isolates,leaves,4,true).excludes()
            || evaluate_components(j,edges,isolates,leaves,5,true).excludes()
            || (leaves==2 && evaluate_components(j,edges,isolates,leaves,4,true,true).excludes());
    }
    return evaluate(j, count/2, 4).excludes() || evaluate(j, count/2, 5).excludes()
        || evaluate(j, count/2, 4, true).excludes();
}
} // namespace matching_average
