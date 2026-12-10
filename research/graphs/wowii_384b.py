"""Reproduce the finite WOWII 384b census with Python and NetworkX.

Run with --check to regenerate the data in memory and compare with the saved
artifacts. Vertex labels in every graph6 string are 0,...,n-1.
"""

import argparse
import csv
import hashlib
import io
import json
import platform
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

import networkx as nx


ROOT = Path(__file__).resolve().parent
SMALL_COUNTS = {3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}
FIELDS = ("family", "n", "id", "graph6", "triangles_by_vertex", "distinct_counts",
          "gamma2", "witness_mask", "bound", "slack", "alternative_bound")


def adjacency_masks(graph):
    return [sum(1 << w for w in graph[v]) for v in range(len(graph))]


def triangle_counts(adj):
    # Each triangle at v contributes once through each of its other vertices.
    return [sum((row & adj[w]).bit_count() for w in range(len(adj))
                if row & (1 << w)) // 2 for row in adj]


def smallest_two_dominating_set(adj):
    forced = sum(1 << v for v, row in enumerate(adj) if row.bit_count() < 2)
    free = [v for v in range(len(adj)) if not forced & (1 << v)]
    for extra_size in range(len(free) + 1):
        for extra in combinations(free, extra_size):
            chosen = forced | sum(1 << v for v in extra)
            if all(chosen & (1 << v) or (chosen & adj[v]).bit_count() >= 2 for v in free):
                return chosen
    raise AssertionError("The whole vertex set must be feasible")


def reference_values(graph):
    # Independent definitions: enumerate triangles as triples, and find the
    # largest omitted set X such that each v in X retains two neighbours.
    n = len(graph)
    neighbours = [set(graph[v]) for v in range(n)]
    counts = [0] * n
    for a, b, c in combinations(range(n), 3):
        if b in neighbours[a] and c in neighbours[a] and c in neighbours[b]:
            for v in (a, b, c):
                counts[v] += 1
    for size in range(n, -1, -1):
        for omitted in combinations(range(n), size):
            removed = set(omitted)
            if all(len(neighbours[v] - removed) >= 2 for v in omitted):
                return counts, n - size
    raise AssertionError("Omitting no vertices must be feasible")


def signature(graph):
    # Only a bucket key. Full isomorphism decides whether to discard a graph.
    degrees = dict(graph.degree())
    return tuple(sorted(tuple(sorted(degrees[w] for w in graph[v])) for v in graph))


def all_small_graphs():
    atlas = [g for g in nx.graph_atlas_g() if len(g) >= 3 and nx.is_connected(g)]
    for graph in atlas:
        yield "all_connected", graph.name, graph
    # Every connected 8-vertex graph has a vertex whose removal leaves a
    # connected graph: delete any leaf of a spanning tree.
    buckets = defaultdict(list)
    for parent in atlas:
        if len(parent) != 7:
            continue
        for mask in range(1, 1 << 7):
            graph = parent.copy()
            graph.add_edges_from((7, v) for v in range(7) if mask & (1 << v))
            bucket = buckets[signature(graph)]
            if any(nx.is_isomorphic(graph, previous) for previous in bucket):
                continue
            bucket.append(graph)
            yield "all_connected", f"{parent.name}+{mask:02x}", graph


def threshold_graphs():
    for n in range(9, 15):
        for prefix in product("01", repeat=n - 2):
            word = "".join(prefix) + "1"
            graph = nx.empty_graph(n)
            for v, digit in enumerate(word, start=1):
                if digit == "1":
                    graph.add_edges_from((u, v) for u in range(v))
            yield "connected_threshold", word, graph


def graph_result(family, name, graph):
    n = len(graph)
    adj = adjacency_masks(graph)
    triangles = triangle_counts(adj)
    chosen = smallest_two_dominating_set(adj)
    gamma = chosen.bit_count()
    reference_triangles, reference_gamma = reference_values(graph)
    if (triangles, gamma) != (reference_triangles, reference_gamma):
        raise ValueError(f"Independent invariants disagree for {family}/{name}")
    distinct = len(set(triangles))
    bound = (2 * n - distinct) // 2
    graph6 = nx.to_graph6_bytes(graph, nodes=range(n), header=False).decode().strip()
    return (family, n, name, graph6, " ".join(map(str, triangles)), distinct,
            gamma, chosen, bound, bound - gamma, (n - distinct) // 2)


def census():
    csv_buffer = io.StringIO()
    writer = csv.writer(csv_buffer, lineterminator="\n")
    writer.writerow(FIELDS)
    groups = defaultdict(lambda: {"graphs": 0, "slack_histogram": Counter(),
                                  "alternative_violations": 0, "tightened_violations": 0,
                                  "max_distinct_counts": 0, "tight_by_distinct_counts": Counter()})
    for graph_family in (all_small_graphs(), threshold_graphs()):
        for family, name, graph in graph_family:
            row = graph_result(family, name, graph)
            writer.writerow(row)
            _, n, _, _, _, distinct, gamma, _, bound, slack, alternative = row
            stats = groups[family, n]
            stats["graphs"] += 1
            stats["slack_histogram"][slack] += 1
            stats["alternative_violations"] += gamma > alternative
            stats["tightened_violations"] += gamma > bound - 1
            stats["max_distinct_counts"] = max(stats["max_distinct_counts"], distinct)
            if slack == 0:
                stats["tight_by_distinct_counts"][distinct] += 1

    expected = {("all_connected", n): count for n, count in SMALL_COUNTS.items()}
    expected.update({("connected_threshold", n): 2 ** (n - 2) for n in range(9, 15)})
    counts = {key: stats["graphs"] for key, stats in groups.items()}
    if counts != expected:
        raise ValueError(f"Unexpected coverage: {counts}")
    csv_bytes = csv_buffer.getvalue().encode("utf-8")
    summary = {
        "problem": "Written on the Wall II 384b",
        "bound": "(2*n - number_of_distinct_vertex_triangle_counts) // 2",
        "runtime": {"python": platform.python_version(), "networkx": nx.__version__},
        "total_graphs": sum(counts.values()),
        "independent_graphwise_comparisons": sum(counts.values()),
        "counterexamples": sum(amount for stats in groups.values()
                               for slack, amount in stats["slack_histogram"].items() if slack < 0),
        "csv_sha256": hashlib.sha256(csv_bytes).hexdigest(),
        "by_family_and_order": [dict(family=f, n=n, **s) for (f, n), s in sorted(groups.items())],
    }
    json_bytes = (json.dumps(summary, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    return {"wowii_384b_cases.csv": csv_bytes, "wowii_384b_results.json": json_bytes}, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    files, summary = census()
    for name, data in files.items():
        path = ROOT / name
        if args.check:
            if path.read_bytes() != data:
                raise SystemExit(f"Reproduction differs: {name}")
        else:
            path.write_bytes(data)
    print(f"{summary['total_graphs']} graphs, {summary['counterexamples']} counterexamples, "
          f"CSV SHA-256 {summary['csv_sha256']}")


if __name__ == "__main__":
    main()
