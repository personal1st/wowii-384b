"""Recount every removable set of an explicit degree-eight M=19 graph."""

import argparse
import json
from itertools import combinations
from pathlib import Path

import networkx as nx

from m21_example import enumerate_deletions


ROWS = [
    65536, 60100, 8258, 37120, 75008, 66048, 63750, 55298, 104024,
    122146, 66320, 62146, 11208, 120918, 10946, 11210, 10033,
]


DEGREE_NINE_ROWS = [
    65536, 18432, 36992, 66816, 66336, 67088, 61440, 59396, 78872,
    89136, 111400, 62082, 61252, 122304, 47810, 97476, 42809,
]


def verify(rows, centre, degree, neighbourhood_code, expected, maximum_count=19):
    graph = nx.Graph()
    graph.add_nodes_from(range(17))
    graph.add_edges_from((v, w) for v, w in combinations(graph, 2) if rows[v] >> w & 1)
    assert all(sum(1 << w for w in graph[v]) == rows[v] for v in graph)
    assert nx.is_connected(graph)
    counts = [0] * 17
    positive = nx.Graph()
    for v, w, z in combinations(graph, 3):
        if graph.has_edge(v, w) and graph.has_edge(w, z) and graph.has_edge(z, v):
            positive.add_edges_from(((v, w), (w, z), (z, v)))
            for u in (v, w, z):
                counts[u] += 1
    assert len(set(counts)) == 17 and max(counts) == counts[centre] == maximum_count
    assert sorted(set(graph) - set(positive)) == [0] and set(graph[0]) == {16}
    assert sorted(set(graph.edges()) - {tuple(sorted(e)) for e in positive.edges()}) == [(0, 16)]
    assert positive.degree[centre] == graph.degree[centre] == degree
    local = positive.subgraph(positive[centre])
    assert nx.is_isomorphic(local, nx.from_graph6_bytes(neighbourhood_code.encode()))
    full = enumerate_deletions(graph)
    core = enumerate_deletions(positive)
    assert full["maximum"] == expected[0] and full["removable_by_size"][9:11] == expected[1:]
    return dict(adjacency_masks=rows, graph6=nx.to_graph6_bytes(graph, header=False).decode().strip(),
                triangles_by_vertex=counts, centre=centre, centre_neighbours=sorted(graph[centre]),
                centre_degree_original=graph.degree[centre], centre_degree_positive=positive.degree[centre],
                neighbourhood_graph6=neighbourhood_code, pendant_edge=[0, 16],
                full_graph=full, positive_subgraph=core)


def evaluate():
    in_branch = verify(ROWS, 11, 8, "GzeR^w", [10, 707, 46])
    # The eight-neighbour code is the representative of this project's catalogue.
    in_branch["neighbourhood_catalogue_graph6"] = in_branch["neighbourhood_graph6"]
    in_branch["nearby_degree_nine"] = verify(DEGREE_NINE_ROWS, 13, 9, 'H@Q}]{p', [9, 488, 0])
    return in_branch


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
