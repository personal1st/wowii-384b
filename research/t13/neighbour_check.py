"""Replay every accepted cone as an ordinary graph using closed-form deletion masks.

Also compare orders <=8 with the separate NetworkX / connected graph catalogue.
"""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

import networkx as nx


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph_small"))
from extend import neighbourhoods


@lru_cache(None)
def seven_sets(n):
    return [(sum(1 << v for v in vs), vs) for vs in combinations(range(n), 7)]


def can_delete_seven(j):
    n = len(j)
    rows = [sum(1 << u for u in j[v]) | (1 << n) for v in range(n)] + [(1 << n) - 1]
    for mask, vertices in seven_sets(n + 1):
        if all((rows[v] & ~mask).bit_count() >= 2 for v in vertices):
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=HERE.parents[1] / ".lake/t13/cones.g6")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    counters = Counter()
    small_reference = Counter()
    sha = hashlib.sha256()
    with args.file.open("rb") as stream:
        for raw in stream:
            sha.update(raw)
            j = nx.from_graph6_bytes(raw.rstrip())
            n = len(j)
            m = j.number_of_edges()
            degrees = [d for v, d in j.degree()]
            if not (6 <= n <= 12 and m >= 12 and min(degrees) >= 1 and max(degrees) <= 6):
                raise ValueError(f"invalid candidate: {raw!r}")
            if can_delete_seven(j):
                raise ValueError(f"seven removable vertices found inside cone: {raw!r}")
            counters[n, m] += 1
    for j in neighbourhoods():
        n = len(j)
        m = j.number_of_edges()
        if n >= 6 and m >= 12 and max(dict(j.degree()).values()) <= 6 and not can_delete_seven(j):
            small_reference[n, m] += 1
    if small_reference != {key: val for key, val in counters.items() if key[0] <= 8}:
        raise ValueError("independent small-order census differs")
    data = {
        "sha256": sha.hexdigest(),
        "candidates": counters.total(),
        "independent_catalogue_candidates_through_eight": small_reference.total(),
        "by_order_then_edge_count": {
            n: {m: count for (q, m), count in sorted(counters.items()) if q == n}
            for n in range(6, 13)
        },
    }
    encoded = json.dumps(data, indent=2) + "\n"
    dest = HERE / "neighbour_census.json"
    if args.check:
        if encoded.encode() != dest.read_bytes():
            raise SystemExit("stored candidate census differs")
    else:
        dest.write_bytes(encoded.encode())
    print(encoded, end="")


if __name__ == "__main__":
    main()
