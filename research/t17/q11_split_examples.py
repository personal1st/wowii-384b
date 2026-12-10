"""Optimize five graph6 examples and certify their upper bounds across a cut."""
import json
from itertools import combinations
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


LEFT = {1, 2, 6, 7, 11, 12, 13, 14, 15}
RIGHT = {3, 4, 5, 8, 9, 10, 16}
LEFT_ROWS = {1, 2, 6, 7}
RIGHT_ROWS = {3, 4, 5}


def subsets(points):
    ordered = sorted(points)
    for size in range(len(ordered) + 1):
        for choice in combinations(ordered, size):
            yield set(choice)


def satisfied(graph, rows, kept):
    return all(v in kept or len(set(graph[v]) & kept) >= 2 for v in rows)


def check_graph(maximum, graph):
    vertices = set(graph)
    if vertices != {0} | LEFT | RIGHT or graph.degree(0) != 1:
        raise ValueError("expected a leaf at zero and the specified partition")
    counts = nx.triangles(graph)
    if not (nx.is_connected(graph) and len(set(counts.values())) == 17
            and graph.degree(15) == 11 and max(counts.values()) == counts[15] == maximum):
        raise ValueError("wrong graph or branch")


def optimal_kept(graph):
    n = len(graph)
    # x[v] = 1 if v stays. Each removed point needs two kept neighbours.
    matrix = nx.to_numpy_array(graph, nodelist=range(n)) + 2 * np.eye(n)
    result = milp(np.ones(n), integrality=np.ones(n), bounds=Bounds(0, 1),
                  constraints=LinearConstraint(matrix, 2, np.inf),
                  options={"mip_rel_gap": 0.0})
    if result.status != 0:
        raise RuntimeError(result.message)
    kept = {v for v, value in enumerate(result.x) if value > 0.5}
    if not satisfied(graph, graph, kept) or abs(result.fun - len(kept)) > 1e-6:
        raise ValueError("optimizer witness fails exact integer checks")
    return kept


def split_lower_bound(graph):
    left_neighbours = {u for v in LEFT_ROWS for u in graph[v]}
    right_neighbours = {u for v in RIGHT_ROWS for u in graph[v]}
    if not (left_neighbours <= LEFT | RIGHT and right_neighbours <= RIGHT):
        raise ValueError("the seven selected rows cross an unexpected boundary")
    boundary = left_neighbours & RIGHT
    bounds = []
    for interface in subsets(boundary):
        left = next(len(s) for s in subsets(LEFT) if satisfied(graph, LEFT_ROWS, s | interface))
        right = next(len(s) for s in subsets(RIGHT)
                     if s & boundary == interface and satisfied(graph, RIGHT_ROWS, s))
        bounds.append(1 + left + right)  # leaf zero is compulsory
        print(f"  right boundary {sorted(boundary)}, kept {sorted(interface)}: "
              f"1 + {left} + {right}")
    return min(bounds)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("q11_examples.json").read_bytes())
    if set(data) != {"31", "32", "33", "34", "35"}:
        raise ValueError("expected the five specified graph6 records")
    for key, case in sorted(data.items()):
        graph = nx.from_graph6_bytes(case["graph6"].encode("ascii"))
        check_graph(int(key), graph)
        kept = optimal_kept(graph)
        print(f"M={key}, optimizer retained {sorted(kept)}")
        bound = split_lower_bound(graph)
        if bound != len(kept):
            raise ValueError("integer lower bound differs from the feasible witness")
        print(f"  exact maximum removable: {len(graph) - bound}")
