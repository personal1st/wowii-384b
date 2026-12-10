"""Replay the two boundary graphs for the eight-point deletion guarantee."""
import argparse
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


HERE = Path(__file__).resolve().parent
EXAMPLES = {
    14: ("M?GOAGadWVIjInA~_", 7, "threshold14.json"),
    15: ("N??G@CWB@@g^F]w~a~w", 8, "sharp.json"),
}


def certificate(n, code, target):
    graph = nx.from_graph6_bytes(code.encode("ascii"))
    neighbours = [set(graph[v]) for v in range(n)]
    triangles = [nx.triangles(graph, v) for v in range(n)]
    if len(graph) != n or not nx.is_connected(graph) or len(set(triangles)) != n:
        raise ValueError("wrong graph order, connectivity, or triangle diversity")
    histogram = []
    witness = []
    for k in range(n + 1):
        count = 0
        for group in combinations(range(n), k):
            deleted = set(group)
            if all(len(neighbours[v] - deleted) >= 2 for v in group):
                if len(witness) < k:
                    witness = list(group)
                count += 1
        histogram.append(count)
    if len(witness) != target:
        raise ValueError(f"expected maximum {target}, obtained {len(witness)}")
    return {
        "order": n, "size": graph.number_of_edges(), "graph6": code,
        "triangles_per_vertex": triangles,
        "adjacency_masks": [sum(1 << v for v in row) for row in neighbours],
        "edges": sorted(sorted(edge) for edge in graph.edges),
        "subsets_checked": 2**n, "removable_subset_counts_by_size": histogram,
        "maximum_removable_set": witness,
        "minimum_2_dominating_set": sorted(set(graph) - set(witness)),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for order, (code, optimum, name) in EXAMPLES.items():
        result = certificate(order, code, optimum)
        data = (json.dumps(result, indent=2) + "\n").encode()
        path = HERE / name
        if args.check:
            if path.read_bytes() != data:
                raise SystemExit(f"certificate differs: {name}")
        else:
            path.write_bytes(data)
        print(f"{name}: {result['subsets_checked']:,} subsets, maximum {optimum}, "
              f"{result['removable_subset_counts_by_size'][optimum]} optimal sets")
