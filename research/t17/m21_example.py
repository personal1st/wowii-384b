"""Recount every removable set of an explicit degree-eight M=21 graph."""

import argparse
import json
from itertools import combinations
from pathlib import Path

import networkx as nx


ROWS = [
    65536, 63680, 8256, 67360, 66816, 66056, 63494, 63490, 54296,
    121896, 86808, 62146, 77762, 121030, 44994, 27586, 13881,
]


def enumerate_deletions(graph):
    vertices = sorted(graph)
    neighbourhoods = {v: set(graph[v]) for v in vertices}
    counts = [0] * (len(vertices) + 1)
    first = {}
    for k in range(len(vertices) + 1):
        for selected in combinations(vertices, k):
            removed = set(selected)
            if all(len(neighbourhoods[v] - removed) >= 2 for v in selected):
                counts[k] += 1
                first.setdefault(k, list(selected))
    rank = max(first)
    return dict(checked_subsets=2**len(vertices), removable_by_size=counts,
                maximum=rank, nine_witness=first[9], maximum_witness=first[rank])


def evaluate():
    graph = nx.Graph()
    graph.add_nodes_from(range(17))
    graph.add_edges_from((v, w) for v, w in combinations(graph, 2) if ROWS[v] >> w & 1)
    assert all(sum(1 << w for w in graph[v]) == ROWS[v] for v in graph)
    assert nx.is_connected(graph)
    counts = [0] * 17
    positive = nx.Graph()
    for v, w, z in combinations(graph, 3):
        if graph.has_edge(v, w) and graph.has_edge(w, z) and graph.has_edge(z, v):
            positive.add_edges_from(((v, w), (w, z), (z, v)))
            for u in (v, w, z):
                counts[u] += 1
    centre = counts.index(max(counts))
    assert len(set(counts)) == 17 and max(counts) == 21 and centre == 11
    assert sorted(set(graph) - set(positive)) == [0] and set(graph[0]) == {16}
    assert sorted(set(graph.edges()) - {tuple(sorted(e)) for e in positive.edges()}) == [(0, 16)]
    assert positive.degree[centre] == graph.degree[centre] == 8
    seed = "GFz]~k"
    assert nx.is_isomorphic(positive.subgraph(positive[centre]), nx.from_graph6_bytes(seed.encode()))
    full = enumerate_deletions(graph)
    core = enumerate_deletions(positive)
    assert full["maximum"] == 10 and full["removable_by_size"][9:11] == [1752, 316]
    return dict(adjacency_masks=ROWS, graph6=nx.to_graph6_bytes(graph, header=False).decode().strip(),
                triangles_by_vertex=counts, centre=centre, centre_neighbours=sorted(graph[centre]),
                centre_degree_original=graph.degree[centre], centre_degree_positive=positive.degree[centre],
                neighbourhood_catalogue_graph6=seed, pendant_edge=[0, 16],
                full_graph=full, positive_subgraph=core)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = evaluate()
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    if args.check and result != json.loads(receipt.read_text(encoding="utf-8")):
        raise ValueError("saved example receipt differs")
    print(json.dumps(result))
