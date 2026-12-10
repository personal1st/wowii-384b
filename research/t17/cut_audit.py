"""Independently repeat the six- and seven-vertex marked censuses using the graph atlas."""

from itertools import combinations, product
import json
from pathlib import Path

import networkx as nx
import numpy as np


def systems_have_representatives(domains, assigned=frozenset()):
    if not domains:
        return True
    return any(systems_have_representatives(domains[1:], assigned | {value})
               for value in domains[0] - assigned)


def check_order(n, target):
    atlas = [g for g in nx.graph_atlas_g() if len(g) == n]
    graph_count = profile_count = 0
    all_marks = np.asarray(list(product(range(3), repeat=n)), dtype=np.int8)
    vertex_set = set(range(n))
    deletion_sets = list(combinations(range(n), target))
    for graph in atlas:
        neighbors = [set(graph[v]) for v in graph]
        triangles = nx.triangles(graph)
        profiles = all_marks
        for v, near in enumerate(neighbors):
            can_be_zero = (len(near) >= 3 and triangles[v] >= 2
                           and all(near & neighbors[u] for u in near))
            if not can_be_zero:
                profiles = profiles[profiles[:, v] > 0]
            if len(near) < 2:
                profiles = profiles[profiles[:, v] == 2]
        for delete in deletion_sets:
            kept = vertex_set.difference(delete)
            available = np.asarray([len(neighbors[v] & kept) for v in delete])
            profiles = profiles[np.any(profiles[:, delete] + available < 2, axis=1)]
            if not len(profiles):
                break
        count = 0
        for c in profiles:
            marked = {v for v in graph if c[v]}
            domains = []
            for v in graph:
                if c[v] == 0:
                    domains.append({triangles[v]})
                if c[v] == 1:
                    domains.append(set(range(max(2, triangles[v] + 1),
                                             triangles[v] + len(neighbors[v] & marked) + 1)))
            count += systems_have_representatives(sorted(domains, key=len))
        graph_count += bool(count)
        profile_count += count
    return len(atlas), graph_count, profile_count


if __name__ == "__main__":
    receipt = json.loads(Path(__file__).with_name("cut_census.json").read_bytes())
    rows = {r["run"]: r for r in receipt["residual_runs"]}
    for n, k in [(6, 4), (7, 5)]:
        r = rows[f"{n}-{k}"]
        expected = tuple(r[key] for key in ("graphs", "surviving_graphs", "surviving_profiles"))
        actual = check_order(n, k)
        if actual != expected:
            raise SystemExit(f"atlas census mismatch: {actual} versus {expected}")
        print(f"order={n} target={k} all_graphs={actual[0]} "
              f"surviving_graphs={actual[1]} surviving_profiles={actual[2]}")
