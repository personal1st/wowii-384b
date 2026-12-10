"""Independent cone search for Graffiti.pc 384b, triangle-count diversity >= 11."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graph_small"))
from extend import neighbourhoods


def rows(graph):
    return tuple(sum(1 << j for j in graph[i]) for i in graph)


def graph(adj):
    g = nx.Graph()
    g.add_nodes_from(range(len(adj)))
    g.add_edges_from((i, j) for i, row in enumerate(adj) for j in range(i) if row >> j & 1)
    return g


@lru_cache(None)
def subsets(n, k):
    if k < 0 or k > n:
        return ()
    return tuple((t, sum(1 << i for i in t)) for t in combinations(range(n), k))


def removable(adj, k):
    n = len(adj)
    full = (1 << n) - 1
    for t, keep in subsets(n, n - k):
        seen = twice = 0
        for i in t:
            v = adj[i]
            twice |= seen & v
            seen |= v
        if (twice | keep) == full:
            yield full ^ keep


def has_six(adj):
    witness = next(removable(adj, 6), None)
    if witness is None:
        return False
    removed = [i for i in range(len(adj)) if witness >> i & 1]
    kept = [i for i in range(len(adj)) if not (witness >> i & 1)]
    assert len(removed) == 6
    assert all(sum((adj[i] >> j) & 1 for j in kept) >= 2 for i in removed)
    return True


def append_one(adj, bits):
    new = 1 << len(adj)
    return tuple(x | (new if bits >> i & 1 else 0) for i, x in enumerate(adj)) + (bits,)


def cone(adj):
    return append_one(adj, (1 << len(adj)) - 1)


def edge_count(adj):
    return sum(x.bit_count() for x in adj) // 2


def child_neighbourhoods(parents):
    buckets = defaultdict(list)
    for adj in parents:
        n = len(adj)
        saturated = sum(1 << i for i in range(n) if adj[i].bit_count() == 5)
        for bits in range(1, 1 << n):
            if bits & saturated or bits.bit_count() > 5:
                continue
            a = append_one(adj, bits)
            if has_six(cone(a)):
                continue
            ds = [row.bit_count() for row in a]
            key = tuple(sorted((ds[i], tuple(sorted(ds[j] for j in range(n + 1) if a[i] >> j & 1)))
                               for i in range(n + 1)))
            g = graph(a)
            if any(nx.is_isomorphic(g, old) for old in buckets[key]):
                continue
            buckets[key].append(g)
            yield a


def all_neighbourhoods():
    groups = defaultdict(list)
    for g in neighbourhoods():
        a = rows(g)
        if max(x.bit_count() for x in a) <= 5 and not has_six(cone(a)):
            groups[len(a)].append(a)
    for n in (9, 10):
        groups[n] = list(child_neighbourhoods(groups[n-1]))
        # The disjoint union of five edges cannot be grown from an isolate-free
        # nine-vertex graph. Every other isolate-free ten-vertex graph can.
        if n == 10:
            matching = tuple(1 << (i ^ 1) for i in range(n))
            assert not has_six(cone(matching))
            groups[n].append(matching)
        print(f"generated size {n}: {len(groups[n])}", file=sys.stderr, flush=True)
    return groups


def triangle_counts(a):
    return tuple(sum((a[i] & row).bit_count() for i in range(len(a)) if row >> i & 1) // 2 for row in a)


def extend(seed, masks):
    a = append_one(seed, masks[0])
    if len(masks) == 2:
        a = append_one(a, masks[1] | (1 << len(seed)))
    return a


def submasks(mask):
    b = mask
    while b:
        yield b
        b = (b - 1) & mask
    yield 0


def components(seed, good):
    full = (1 << len(seed)) - 1
    intersection = full
    for witness in good:
        intersection &= witness
    for row in range(full + 1):
        if row.bit_count() >= 2 and all((row & ~s).bit_count() <= 1 for s in good):
            yield (row,)
    yield from combinations_with_replacement(submasks(intersection), 2)


def five_seeds(a, stats):
    n = len(a)
    if next(removable(a, 5), None) is not None:
        yield a
        return
    good = list(removable(a, 4))
    assert good
    assert len(set(triangle_counts(a)) | {0}) < 11
    assert all(any(not (((1 << i) | (1 << j)) & w) for w in good)
               for i, j in combinations(range(n), 2))
    # Pair avoidance implies every one-point attachment of size >=2 gives a five-witness.
    # Otherwise every outside vertex has at most one neighbour in the seed.
    # An outside edge touching any such neighbour now gives a five-witness.
    stats["cones_requiring_seed_enlargement"] += 1
    for row in range(1 << n):
        if row.bit_count() >= 2:
            yield append_one(a, row)
    small = (0,) + tuple(1 << i for i in range(n))
    for a1, a2 in combinations_with_replacement(small, 2):
        if a1 or a2:
            yield extend(a, (a1, a2))


def check_seed(seed, center, m, stats):
    def feasible(a):
        ts = triangle_counts(a)
        return ts[center] == m and max(ts) <= m

    if not feasible(seed):
        return
    if has_six(seed):
        return
    good = list(removable(seed, 5))
    assert good
    stats["seeds_with_five"] += 1
    types = []
    for masks in components(seed, good):
        a = extend(seed, masks)
        ts = triangle_counts(a)
        if not any(ts[len(seed):]) or ts[center] != m or max(ts) > m:
            continue
        if has_six(a):
            stats["single_components_pruned_by_six"] += 1
            continue
        types.append(masks)
    def visit(a, start, used):
        ts = triangle_counts(a)
        if max(ts) > m:
            return
        if used >= 2 and has_six(a):
            stats["multiple_components_pruned_by_six"] += 1
            return
        stats["extensions_without_six"] += 1
        assert tuple(nx.triangles(graph(a)).values()) == ts
        diversity = len(set(ts) | {0})
        stats["max_diversity_allowing_zero"] = max(stats["max_diversity_allowing_zero"], diversity)
        if diversity >= 11:
            raise AssertionError((a, ts))
        if used < 5:
            for i in range(start, len(types)):
                visit(extend(a, types[i]), i, used+1)
    visit(seed, 0, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    groups = all_neighbourhoods()
    report = {}
    for n in sorted(groups):
        stats = Counter()
        stats["isolate_free_neighbourhoods_without_six"] = len(groups[n])
        for a in groups[n]:
            m = edge_count(a)
            if m < 10:
                continue
            stats["cones_with_at_least_ten_triangles"] += 1
            for seed in five_seeds(cone(a), stats):
                check_seed(seed, n, m, stats)
        report[n] = dict(sorted(stats.items()))
        print(f"checked size {n}: {dict(stats)}", file=sys.stderr, flush=True)
    data = json.dumps(report, indent=2) + "\n"
    dest = Path(__file__).with_name("independent_cones.json")
    if args.check:
        if data.encode() != dest.read_bytes():
            sys.exit("Stored result differs")
    else:
        dest.write_bytes(data.encode())
    print(data, end="")


if __name__ == "__main__":
    main()
