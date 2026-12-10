"""Independent classification at order fourteen via a perfect matching.

Every component is either C4 or a graph formed by attaching one independent
leaf to every vertex of a smaller graph. See neighbourhoods.md for the proof.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


def order_fourteen():
    atlas = nx.graph_atlas_g()
    eight = [(s, sum(1 << x for x in s)) for s in combinations(range(15), 8)]
    for squares in range(4):
        k = 7 - 2*squares
        for base in atlas:
            if len(base) != k:
                continue
            j = base.copy()
            j.add_edges_from((v, v+k) for v in range(k))
            for _ in range(squares):
                j = nx.disjoint_union(j, nx.cycle_graph(4))
            if j.number_of_edges() < 14 or max(dict(j.degree()).values()) > 7:
                continue
            rows = [sum(1 << x for x in j[v]) | (1 << 14) for v in range(14)]
            rows.append((1 << 14)-1)
            if any(all((rows[v] & ~mask).bit_count() >= 2 for v in s) for s, mask in eight):
                continue
            yield j


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path,
                        default=Path(__file__).resolve().parents[2] / ".lake/t15/neighbours-14-atlas.g6")
    dest = parser.parse_args().out
    dest.parent.mkdir(parents=True, exist_ok=True)
    hist = Counter()
    with dest.open("wb") as f:
        for j in order_fourteen():
            f.write(nx.to_graph6_bytes(j, header=False))
            hist[j.number_of_edges()] += 1
    print(json.dumps(dict(sorted(hist.items()))))
