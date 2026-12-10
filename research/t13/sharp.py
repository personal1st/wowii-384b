"""Construct a sharp t=13 graph and check every removable subset directly."""
import argparse
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


def removable_histogram(neighbour_sets):
    vertices = range(len(neighbour_sets))
    histogram, witness = [], []
    for k in range(len(vertices) + 1):
        count = 0
        for group in combinations(vertices, k):
            removed = set(group)
            if all(len(neighbour_sets[v] - removed) >= 2 for v in group):
                if len(witness) < k:
                    witness = list(group)
                count += 1
        histogram.append(count)
    return histogram, witness


def threshold_example():
    # A surviving configuration of the seven-point search, with zero realized.
    code = "K??g`RBJy~A~"
    graph = nx.from_graph6_bytes(code.encode("ascii"))
    values = [nx.triangles(graph, v) for v in graph]
    histogram, witness = removable_histogram([set(graph[v]) for v in graph])
    if not nx.is_connected(graph) or len(set(values)) != 12 or len(witness) != 6:
        raise ValueError("twelve-value boundary example failed")
    return {
        "order": len(graph), "size": graph.number_of_edges(), "graph6": code,
        "triangles_per_vertex": values, "subsets_checked": 2**len(graph),
        "removable_subset_counts_by_size": histogram, "maximum_removable_set": witness,
    }


def certificate():
    here = Path(__file__).resolve().parent
    previous = json.loads((here.parent / "t11/sharp.json").read_text())
    graph = nx.from_graph6_bytes(previous["graph6"].encode("ascii"))
    graph.add_edges_from((11, v) for v in (3, 6, 12))
    graph.add_edges_from((12, v) for v in (2, 3, 6, 9, 10))
    labels = sorted(graph, key=nx.triangles(graph).get)
    graph = nx.relabel_nodes(graph, {v: i for i, v in enumerate(labels)})
    vertices = list(range(len(graph)))
    values = [nx.triangles(graph, v) for v in vertices]
    degrees = [set(graph[v]) for v in vertices]
    if not nx.is_connected(graph) or len(set(values)) != 13:
        raise ValueError("construction has the wrong connectivity or diversity")
    histogram, witness = removable_histogram(degrees)
    if len(witness) != 7:
        raise ValueError(f"expected a sharp graph, got maximum {len(witness)}")
    # Explicit node order makes the graph6 byte labels match the certificate.
    ordered = nx.Graph()
    ordered.add_nodes_from(vertices)
    ordered.add_edges_from(graph.edges)
    code = nx.to_graph6_bytes(ordered, header=False).decode("ascii").strip()
    replay = nx.from_graph6_bytes(code.encode("ascii"))
    if any(set(replay[v]) != degrees[v] for v in vertices):
        raise ValueError("graph6 changed a vertex label")
    return {
        "order": len(graph), "size": graph.number_of_edges(), "graph6": code,
        "vertex_labels": "0 through 12, in increasing triangle count",
        "new_to_original_labels": labels,
        "adjacency_masks": [sum(1 << u for u in nbrs) for nbrs in degrees],
        "edges": sorted(sorted(e) for e in graph.edges),
        "triangles_per_vertex": values,
        "subsets_checked": 2 ** len(graph),
        "removable_subset_counts_by_size": histogram,
        "maximum_removable_set": witness,
        "minimum_2_dominating_set": sorted(set(vertices) - set(witness)),
        "radius_two_centers": [v for v in vertices if nx.eccentricity(graph, v) <= 2],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--threshold", action="store_true", help="check the twelve-value boundary example")
    args = parser.parse_args()
    path = Path(__file__).with_name("threshold12.json" if args.threshold else "sharp.json")
    data = json.dumps(threshold_example() if args.threshold else certificate(), indent=2) + "\n"
    if args.check:
        if data.encode() != path.read_bytes():
            raise SystemExit("certificate differs")
    else:
        path.write_bytes(data.encode())
    print(data, end="")
