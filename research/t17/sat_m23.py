"""Check the two degree-eight cones at maximum triangle count 23."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

import networkx as nx


def local_graphs():
    for w in nx.graph_atlas_g():
        if len(w) != 7:
            continue
        high = [v for v in w if w.degree[v] >= 2]
        if (len(high) <= 3 and sum(w.degree[v] >= 3 for v in high) <= 1
                and all(w.has_edge(a, b) for a, b in combinations(high, 2))):
            yield w


def bounded_vectors(length, budget):
    if not length:
        yield ()
        return
    for first in range(budget+1):
        for suffix in bounded_vectors(length-1,budget-first):
            yield (first,*suffix)


def assignments(w, max_size, budget=18, check_limit=lambda: None):
    edges = list(w.edges())
    triangle_counts = nx.triangles(w)
    base = [triangle_counts[v] for v in range(7)]
    cap = (2 * budget + sum(base) - 28) // 3
    # For fixed mixed one-exterior counts e[v], t[a,b] is the number of
    # common seed neighbours on an exterior edge and is never negative.
    for charges in bounded_vectors(7,cap):
        check_limit()
        spent = sum(charges)
        if any(e not in max_size for e in charges):
            continue
        sizes = [max_size[e] for e in charges]
        hi = [min(sizes[a], sizes[b]) for a,b in edges]
        start = [charges[v] + base[v] for v in w]
        # Each vertex chooses one number in its interval; a greedy interval
        # matching is an upper bound before any edge overlap is assigned.
        top = start.copy()
        for (a,b), bound in zip(edges,hi):
            top[a] += bound
            top[b] += bound
        used = set()
        for finish,begin in sorted(zip(top,start)):
            x = max(begin,1)
            while x in used:
                x += 1
            if x <= finish:
                used.add(x)
        if len(used) != 7:
            continue
        for overlaps in product(*(range(up+1) for up in hi)):
            check_limit()
            if sum(overlaps)+2*spent > budget:
                continue
            vals = start.copy()
            for (a,b),num in zip(edges,overlaps):
                vals[a] += num
                vals[b] += num
            if min(vals) >= 1 and len(set(vals)) == 7:
                yield charges,edges,overlaps,vals


def run():
    report = {}
    for code in ("Gd~v~w", "Gfzn~w"):
        j = nx.from_graph6_bytes(code.encode())
        masks = [[] for _ in range(4)]
        for m in range(256):
            e = sum(((m >> a) & (m >> b) & 1) for a,b in j.edges)
            if e <= 3:
                masks[e].append(m)
        max_size = [max(int.bit_count(m) for m in group) for group in masks]
        stats = Counter(exterior_graphs=0, relaxed_assignments=0)
        for w in local_graphs():
            stats["exterior_graphs"] += 1
            for charges,edges,overlaps,vals in assignments(w,dict(enumerate(max_size))):
                stats["relaxed_assignments"] += 1
        cone = j.copy()
        cone.add_edges_from((8,i) for i in range(8))
        counts = nx.triangles(cone)
        seven = list(sorted(set(cone[6]) & set(cone[7])))
        budget = sum(range(15,23))-sum(counts[i] for i in range(8))
        assert len(seven)==7 and budget==18 and counts[8]==23
        report[code] = dict(stats,shared_neighbours_of_6_7=seven,
                            initial_triangle_counts=[counts[i] for i in range(9)],
                            max_size_by_induced_edge_count_0_to_3=max_size,
                            seed_increment_budget=budget)
    return report


if __name__ == "__main__":
    result = json.dumps(run(),indent=2)+"\n"
    if sys.argv[1:]==["--check"]:
        assert json.loads(result)==json.loads(Path(__file__).with_suffix(".json").read_text())
        print("Both M=23 cone exclusions verified.")
    else:
        print(result,end="")
