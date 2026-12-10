"""Exact high-core decoration search for odd triangle-count diversity 3, 5, 7, 9.

Search counts can include isomorphic decorated graphs.  No isomorphism reduction
is required beyond reusing a connected core of each isomorphism type.
"""

import argparse
from collections import Counter
import csv
import hashlib
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "graphs" / "wowii_384b_cases.csv"
BASE_SHA256 = "57b833be5ab1f535fa6e43f656381601b7803af8364c9c1feee0cd25a26c1b92"
EXPECTED = [0, 1, 1, 2, 6, 21, 112, 853, 11117]


def bases():
    yield nx.empty_graph(1)
    yield nx.complete_graph(2)
    with BASE.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if row["family"] == "all_connected" and 3 <= int(row["n"]) <= 8:
                yield nx.from_graph6_bytes(row["graph6"].encode("ascii"))


def adjacency(graph):
    return [sum(1 << w for w in graph[v]) for v in range(len(graph))]


def deletable(rows, size):
    """Look for a removable set of exactly size; each chosen vertex needs two outside."""
    eligible = [v for v, neighbours in enumerate(rows) if neighbours.bit_count() >= 2]
    for vertices in combinations(eligible, size):
        mask = sum(1 << v for v in vertices)
        if all((rows[v] & ~mask).bit_count() >= 2 for v in vertices):
            return vertices
    return None


def edge_decorations(edges, required, k, slack):
    """Each edge carries at most one ear; the endpoint repetition budget is slack."""
    used = 0
    repeat = 0
    for u, v in required:
        ends = (1 << u) | (1 << v)
        repeat |= used & ends
        used |= ends
    if 2 * len(required) - used.bit_count() > slack or len(required) > k:
        return

    def extend(start, selected, covered, repeated):
        yield selected, covered, repeated
        if len(selected) == k:
            return
        for index in range(start, len(edges)):
            edge = edges[index]
            ends = (1 << edge[0]) | (1 << edge[1])
            covered_next = covered | ends
            if 2 * (len(selected) + 1) - covered_next.bit_count() > slack:
                continue
            yield from extend(index + 1, selected + [edge], covered_next, repeated | (covered & ends))

    yield from extend(0, required, used, repeat)


def crosscheck_edge_generator():
    """Compare recursive ear placements with direct combinations on complete host graphs."""
    checked = 0
    for h in range(1, 9):
        edges = list(combinations(range(h), 2))
        k = (h + 1) // 2
        slack = 2 * k - h
        for pattern in ([], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (2, 3)]):
            if not set(pattern).issubset(edges):
                continue
            optional = [edge for edge in edges if edge not in pattern]
            direct = set()
            for size in range(len(pattern), k + 1):
                for extra in combinations(optional, size - len(pattern)):
                    chosen = [*pattern, *extra]
                    endpoints = {v for edge in chosen for v in edge}
                    if 2 * size - len(endpoints) <= slack:
                        direct.add(tuple(sorted(chosen)))
            generated = set()
            for chosen, used, twice in edge_decorations(optional, pattern, k, slack):
                counts = Counter(v for edge in chosen for v in edge)
                assert used == sum(1 << v for v in counts)
                assert twice == sum(1 << v for v in counts if counts[v] == 2)
                generated.add(tuple(sorted(chosen)))
            assert generated == direct
            checked += 1
    return checked


def realize(core_rows, ears, root, leaf):
    rows = core_rows.copy()
    for u, v in ears:
        i = len(rows)
        rows[u] |= 1 << i
        rows[v] |= 1 << i
        rows.append((1 << u) | (1 << v))
    if root is not None:
        i = len(rows)
        rows[root] |= (1 << i) | (1 << (i + 1))
        rows.extend([(1 << root) | (1 << (i + 1)), (1 << root) | (1 << i)])
    if leaf is not None:
        i = len(rows)
        rows[leaf] |= 1 << i
        rows.append(1 << leaf)
    return rows


def triangle_counts(rows):
    return [sum((neighbours & rows[u]).bit_count() for u in range(len(rows))
                if neighbours & (1 << u)) // 2 for neighbours in rows]


def search_core(graph, stats):
    h = len(graph)
    k = (h + 1) // 2
    target_t = 2 * k + 1
    slack = 2 * k - h
    stats["input_cores"] += 1
    rows = adjacency(graph)
    triangle = triangle_counts(rows)
    # Each high vertex's triangle count rises by at most 1+slack.
    possible = {0, 1}
    for count in triangle:
        possible.update(range(count, count + 2 + slack))
    if len(possible) < target_t:
        stats["cores_pruned_by_triangle_values"] += 1
        return
    if deletable(rows, k + 1) is not None:
        stats["cores_pruned_by_existing_witness"] += 1
        return
    required, optional = [], []
    for u, v in graph.edges:
        (optional if rows[u] & rows[v] else required).append((u, v))
    degrees = [s.bit_count() for s in rows]
    for ears, used, twice in edge_decorations(optional, required, k, slack):
        stats["edge_placements"] += 1
        roots = [None]
        if slack == 1 and not twice and len(ears) < k:
            # A paired ear costs one endpoint repeat by itself.
            roots.extend(v for v in range(h) if not used & (1 << v))
        for root in roots:
            high_tri = [triangle[v] + ((used >> v) & 1) + ((twice >> v) & 1) + (v == root)
                        for v in range(h)]
            if not min(high_tri):
                continue
            counts = set(high_tri)
            if ears or root is not None:
                counts.add(1)
            high_deg = [degrees[v] + ((used >> v) & 1) + ((twice >> v) & 1) + 2 * (v == root)
                        for v in range(h)]
            for leaf in [None, *range(h)]:
                if len(counts) + (leaf is not None) != target_t:
                    continue
                if min(d + (v == leaf) for v, d in enumerate(high_deg)) < 3:
                    continue
                decorated = realize(rows, ears, root, leaf)
                actual = triangle_counts(decorated)
                assert actual[:h] == high_tri and len(set(actual)) == target_t
                stats["decorations_with_target_t_and_valid_degrees"] += 1
                witness = deletable(decorated, k + 1)
                if witness is None:
                    raise AssertionError((target_t, rows, ears, root, leaf))
                # Replay the witness by listing distinct retained neighbours.
                keep = set(range(len(decorated))) - set(witness)
                assert all(sum(bool(decorated[v] & (1 << u)) for u in keep) >= 2 for v in witness)
                stats["passing_witnesses"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="compare with the stored JSON")
    args = parser.parse_args()
    base_hash = hashlib.sha256(BASE.read_bytes()).hexdigest()
    if base_hash != BASE_SHA256:
        raise RuntimeError("Connected-core catalogue differs from the verified graph census")
    groups = {h: Counter() for h in range(1, 9)}
    for graph in bases():
        search_core(graph, groups[len(graph)])
    assert [groups[h]["input_cores"] for h in range(1, 9)] == EXPECTED[1:]
    result = {
        "odd_t": [3, 5, 7, 9],
        "base_csv_sha256": base_hash,
        "python_networkx_version": nx.__version__,
        "direct_edge_generator_crosschecks": crosscheck_edge_generator(),
        "by_high_vertex_count": {str(h): dict(sorted(g.items())) for h, g in groups.items()},
        "counterexamples": 0,
    }
    encoded = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    dest = ROOT / "small_cores.json"
    if args.check:
        if dest.read_bytes() != encoded.encode("utf-8"):
            raise SystemExit("Stored result differs")
    else:
        dest.write_bytes(encoded.encode("utf-8"))
    print(encoded, end="")


if __name__ == "__main__":
    main()
