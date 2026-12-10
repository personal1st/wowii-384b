"""Check possible cone extensions for WOWII 384b with nine or ten triangle counts."""

import csv
import hashlib
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

import networkx as nx


K = 4
CASES = Path(__file__).resolve().parents[1] / "graphs" / "wowii_384b_cases.csv"
CASES_SHA256 = "57b833be5ab1f535fa6e43f656381601b7803af8364c9c1feee0cd25a26c1b92"


def neighbourhoods():
    atlas = nx.graph_atlas_g()
    yield from (g for g in atlas if 1 <= len(g) <= 7 and min(dict(g.degree()).values()) > 0)
    parts = [g for g in atlas if 2 <= len(g) <= 6 and nx.is_connected(g)]

    def disconnected(prefix, start, remaining):
        if remaining == 0:
            yield nx.disjoint_union_all(prefix)
        for i in range(start, len(parts)):
            if len(parts[i]) > remaining:
                break  # the atlas is ordered by vertex count
            yield from disconnected(prefix + [parts[i]], i, remaining - len(parts[i]))

    yield from disconnected([], 0, 8)
    assert hashlib.sha256(CASES.read_bytes()).hexdigest() == CASES_SHA256
    with CASES.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if row["family"] == "all_connected" and int(row["n"]) == 8:
                yield nx.from_graph6_bytes(row["graph6"].encode("ascii"))


def removable_masks(adj, k):
    for vertices in combinations(range(len(adj)), k):
        chosen = sum(1 << v for v in vertices)
        if all((adj[v] & ~chosen).bit_count() >= 2 for v in vertices):
            yield chosen


def counts(adj):
    return [sum((row & adj[i]).bit_count() for i in range(len(adj)) if row & (1 << i)) // 2
            for row in adj]


def reference_check(adj, ts, witness):
    # Independent verification using NetworkX triangles and ordinary sets of neighbours.
    graph = nx.Graph()
    graph.add_nodes_from(range(len(adj)))
    graph.add_edges_from((v, u) for v in graph for u in range(v) if adj[v] & (1 << u))
    assert [nx.triangles(graph, v) for v in graph] == ts
    removed = {v for v in graph if witness & (1 << v)}
    assert len(removed) == K + 1
    assert all(len(set(graph[v]) - removed) >= 2 for v in removed)


def masks_of(mask):
    word = mask
    while word:
        yield word
        word = (word - 1) & mask
    yield 0


def attach(adj, component):
    new = adj.copy()
    first = len(adj)
    for j, neighbourhood in enumerate(component):
        i = first + j
        for v in range(first):
            if neighbourhood & (1 << v):
                new[v] |= 1 << i
        row = neighbourhood
        if len(component) == 2:
            row |= 1 << (first + 1 - j)
        new.append(row)
    return new


def positive_components(cone, good, center):
    size = len(cone)
    all_core = (1 << size) - 1
    common = all_core
    for removed in good:
        common &= removed
    # Isolated vertex in the outside graph, or an edge in that graph.
    singleton_types = ((b,) for b in masks_of(all_core)
                       if b.bit_count() >= 2 and all((b & ~s).bit_count() <= 1 for s in good))
    edge_types = combinations_with_replacement(masks_of(common), 2)
    initial = counts(cone)
    types = []
    for group in (singleton_types, edge_types):
        for comp in group:
            extended = counts(attach(cone, comp))
            if extended[center] != initial[center] or not any(extended[size:]):
                continue
            types.append(comp)
    return types, common.bit_count()


def main():
    examined = Counter()
    cone_types = Counter()
    common_sizes = Counter()
    summary = Counter()
    failures = []
    for graph in neighbourhoods():
        q = len(graph)
        examined[q] += 1
        m = graph.number_of_edges()
        if m < 2 * K or max(dict(graph.degree()).values()) > K:
            continue
        cone = [sum(1 << u for u in graph[v]) | (1 << q) for v in range(q)] + [(1 << q) - 1]
        if next(removable_masks(cone, K + 1), None) is not None:
            continue
        good = list(removable_masks(cone, K))
        assert good
        types, common_size = positive_components(cone, good, q)
        common_sizes[common_size] += 1
        cone_types[m] += 1

        def visit(adj, start, used):
            ts = counts(adj)
            if max(ts) > m:
                return
            summary["extensions_checked"] += 1
            if len(set(ts) | {0}) >= 2 * K + 1:
                summary["extensions_meeting_t_bound"] += 1
                witness = next(removable_masks(adj, K + 1), None)
                if witness is None:
                    failures.append({"cone_graph6": nx.to_graph6_bytes(graph, header=False).decode().strip(),
                                     "adjacency_masks": adj, "triangle_values": sorted(set(ts))})
                else:
                    reference_check(adj, ts, witness)
                    summary["independently_verified_witnesses"] += 1
            if used < K:
                for i in range(start, len(types)):
                    visit(attach(adj, types[i]), i, used + 1)

        visit(cone, 0, 0)
    assert examined[8] == 11302
    print(json.dumps({"neighbourhoods_without_isolates": dict(sorted(examined.items())),
                      "possible_cones_by_max_triangle_count": dict(sorted(cone_types.items())),
                      "common_intersection_sizes": dict(sorted(common_sizes.items())),
                      "extension_counts": dict(summary), "unresolved": failures}, indent=2))


if __name__ == "__main__":
    main()
