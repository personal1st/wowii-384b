"""Check the eight-point partial domination lemma by connected components."""
from itertools import combinations
from pathlib import Path
import sys

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graph_core"))
from check_cores import bases


def decompositions(catalogue, remaining, start=0):
    if remaining == 0:
        yield []
        return
    for i in range(start, len(catalogue)):
        graph = catalogue[i]
        if len(graph) > remaining:
            break
        for rest in decompositions(catalogue, remaining - len(graph), i):
            yield [graph, *rest]


def check_graph(graph):
    vertices = set(graph)
    closed = [set(graph[v]) | {v} for v in graph]
    covered = [a | b for a, b in combinations(closed, 2)]
    if vertices in covered:
        return
    counts = {v: graph.degree(v) + t for v, t in nx.triangles(graph).items()}
    components = list(nx.connected_components(graph))
    for k in range(1, 6):
        for marked in combinations(graph, k):
            targets = vertices.difference(marked)
            if (any(c <= targets for c in components)
                    or any(graph.degree(v) < 2 for v in targets)
                    or len({counts[v] for v in targets}) < len(targets)):
                continue
            if not any(targets <= pair for pair in covered):
                raise ValueError((nx.to_graph6_bytes(graph), marked))
    # Six or more marks leave at most two targets, which can be kept themselves.


if __name__ == "__main__":
    catalogue = sorted(bases(), key=len)
    count = 0
    for pieces in decompositions(catalogue, 8):
        check_graph(nx.disjoint_union_all(pieces))
        count += 1
    if count != 12346:
        raise ValueError(("unexpected eight-vertex catalogue size", count))
    print(f"{count} eight-vertex component multisets checked")
