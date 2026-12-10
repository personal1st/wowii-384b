"""Check the small residual blocks in the maximum-domination classification."""
import argparse
import json
from pathlib import Path

import networkx as nx


HERE = Path(__file__).resolve().parent


def masks(size):
    return range(1 << size)


def summarize(graph):
    x = len(graph)
    vertices = (1 << x) - 1
    rows = [sum(1 << j for j in graph[i]) for i in range(x)]
    edges = [(1 << a) | (1 << b) for a, b in graph.edges()]
    dominating = [s for s in masks(x)
                  if all(s & ((1 << i) | rows[i]) for i in range(x))]
    d = min(s.bit_count() for s in dominating)
    if d != x // 2:
        return None
    best = [s for s in dominating if s.bit_count() == d]
    unavailable = vertices
    for s in best:
        unavailable &= ~s
    new_values = set()
    for a in masks(x):
        count = sum(a & edge == edge for edge in edges)
        if all((a & s).bit_count() <= 1 for s in best):
            new_values.add(count)  # an outside singleton adjacent only to X
        if a & ~unavailable:
            continue
        # A singleton also meeting an ordinary pair can gain up to |a|
        # support--X edges and one edge inside the pair. A vertex with an
        # outside partner gains at most |a| triangles from this partner.
        new_values.update(range(count, count + a.bit_count() + 2))
    bounds = []
    for squares in range((15 - x) // 4 + 1):
        supports = (15 - x - 4 * squares) // 2
        low_values = {0, 1, 2}
        if squares:
            low_values.add(3)
        bounds.append(1 + x + supports + len(low_values | new_values))
    return {"graph6": nx.to_graph6_bytes(graph, header=False).decode().strip(),
            "order": x, "domination_number": d, "number_of_minimum_sets": len(best),
            "vertices_in_no_minimum_set": unavailable.bit_count(),
            "outside_triangle_values_upper_set": sorted(new_values),
            "all_triangle_diversity_upper": max(bounds)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    square_leaf = nx.cycle_graph(4)
    square_leaf.add_edge(0, 4)
    path = nx.path_graph(3)
    cases = []
    for graph in nx.graph_atlas_g():
        x = len(graph)
        if x not in (3, 5, 7) or not nx.is_connected(graph):
            continue
        if (min(dict(graph.degree()).values()) < 2
                and not nx.is_isomorphic(graph, path)
                and not nx.is_isomorphic(graph, square_leaf)):
            continue
        result = summarize(graph)
        if result is not None:
            cases.append(result)
    assert len(cases) == 13
    assert all(max(r["outside_triangle_values_upper_set"]) <= 3 for r in cases)
    assert max(r["all_triangle_diversity_upper"] for r in cases) == 15
    output = {"q": 15, "cases": cases}
    receipt = HERE / "sat_neighbour_order.json"
    if args.check:
        if json.loads(receipt.read_bytes()) != output:
            raise SystemExit("Small-block audit differs from the stored result")
    else:
        receipt.write_bytes((json.dumps(output, indent=2) + "\n").encode())
    print({x: (sum(r["order"] == x for r in cases),
               max(r["all_triangle_diversity_upper"] for r in cases if r["order"] == x))
           for x in (3, 5, 7)})


if __name__ == "__main__":
    main()
