"""Audit the small-witness cones and the forced-high-vertex interval bound."""
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path

import networkx as nx

HERE = Path(__file__).resolve().parent


def removable(rows, size):
    for group in combinations(range(len(rows)), size):
        mask = sum(1 << i for i in group)
        if all((rows[i] & ~mask).bit_count() >= 2 for i in group):
            return True
    return False


def intervals_match(intervals):
    # Assign the smallest unused value in each interval, in right-endpoint order.
    # An exchange with an interval ending no earlier preserves any later assignment.
    used = set()
    for lo, hi in sorted(intervals, key=lambda edge: edge[1]):
        for value in range(max(2, lo), hi + 1):
            if value not in used:
                used.add(value)
                break
    return len(used) >= 13


def possible_high_counts(g, maximum):
    forced = [v for v, degree in g.degree() if degree >= 3]
    inside = g.subgraph(forced)
    lower = nx.triangles(g)
    base = nx.triangles(inside)
    for h in (13, 14):
        free = h - len(forced)
        if free < 0:
            continue
        bounds = [(lower[v], min(maximum, base[v] + free * inside.degree(v)
                                 + free * (free - 1) // 2 + 1 + 14 - h))
                  for v in forced]
        if all(lo <= hi for lo, hi in bounds) and intervals_match(bounds + [(2, maximum)] * free):
            return True
    return False


def run():
    catalogue = HERE.parent / "t13" / "cones.g6"
    data = catalogue.read_bytes()
    groups = {}
    for line in data.splitlines():
        j = nx.from_graph6_bytes(line)
        q = len(j)
        m = j.number_of_edges()
        if m < 14:
            continue
        row = groups.setdefault(q, {"five_only": 0, "six": 0,
                                    "five_only_interval_reject": 0,
                                    "six_interval_reject": 0})
        g = j.copy()
        g.add_edges_from((q, i) for i in range(q))
        rows = [sum(1 << u for u in g[v]) for v in g]
        if q >= 11 or max(dict(j.degree()).values()) >= 6 or removable(rows, 6):
            name = "six"
        else:
            if not removable(rows, 5):
                raise RuntimeError((q, line.decode(), "cone has no five-set"))
            name = "five_only"
        row[name] += 1
        if not possible_high_counts(g, m):
            row[name + "_interval_reject"] += 1
    return {"source_sha256": hashlib.sha256(data).hexdigest(), "by_order": groups}


def check_positive_control():
    control = json.loads((HERE / "theory_control.json").read_bytes())
    graph = nx.from_graph6_bytes(control["returned_graph6"].encode("ascii"))
    values = nx.triangles(graph)
    if not nx.is_connected(graph) or list(values.values()) != control["triangles_per_vertex"]:
        raise ValueError("returned control graph has wrong connectivity or counts")
    center = max(values, key=values.get)
    neighbourhood = graph.subgraph(graph[center]).copy()
    neighbourhood.remove_nodes_from(list(nx.isolates(neighbourhood)))
    source = nx.from_graph6_bytes(control["neighbourhood_graph6"].encode("ascii"))
    if not nx.is_isomorphic(neighbourhood, source) or values[center] != control["centre_triangle_count"]:
        raise ValueError("returned graph does not realize the input neighbourhood")
    hist = [sum(all(len(set(graph[v]) - set(s)) >= 2 for v in s)
                for s in combinations(graph, size)) for size in range(len(graph) + 1)]
    if hist != control["removable_histogram"] or max(i for i, c in enumerate(hist) if c) != 7:
        raise ValueError("returned graph is not a positive control for eight-point detection")
    if len(set(values.values())) != control["control_target_diversity"]:
        raise ValueError("wrong diversity in positive control")
    print(f"Verified {2**len(graph):,} subsets of the fourteen-value control graph.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    check_positive_control()
    result = json.dumps(run(), indent=2) + "\n"
    path = HERE / "theory.json"
    if args.check:
        if path.read_bytes() != result.encode():
            raise SystemExit("stored counts differ")
    else:
        path.write_bytes(result.encode())
    print(result, end="")
