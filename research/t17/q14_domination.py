"""Verify the ordinary domination bounds for connected orders 12 and 14."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import factorial, prod
from pathlib import Path

import networkx as nx


def tree_type_and_automorphisms(tree):
    """Root at the centre, splitting its edge if there are two centres."""
    def rooted(u, parent):
        branches = sorted(rooted(v, u) for v in tree[u] if v != parent)
        types = tuple(shape for shape, _ in branches)
        symmetries = prod(count for _, count in branches)
        symmetries *= prod(factorial(n) for n in Counter(types).values())
        return types, symmetries

    centres = nx.center(tree)
    if len(centres) == 1:
        shape, count = rooted(centres[0], None)
        return (1, shape), count
    a, b = centres
    (left, x), (right, y) = sorted([rooted(a, b), rooted(b, a)])
    return (2, left, right), x * y * (2 if left == right else 1)


def check(n):
    k = 2 * n // 5
    # Bit i represents the i-th candidate k-point dominating set.
    containing = [0] * n
    for i, group in enumerate(combinations(range(n), k)):
        for v in group:
            containing[v] |= 1 << i
    hit = [0] * (1 << n)
    for mask in range(1, len(hit)):
        bit = mask & -mask
        hit[mask] = hit[mask - bit] | containing[bit.bit_length() - 1]

    visits, pruned = Counter(), Counter()
    def extend(rows, depth):
        visits[depth] += 1
        eligible = hit[rows[0]]
        for row in rows[1:]:
            eligible &= hit[row]
            if not eligible:
                break
        if eligible:
            pruned[depth] += 1
            return
        leaf = next((v for v, row in enumerate(rows) if row.bit_count() == 2), None)
        if leaf is None:
            raise ValueError(("minimum-degree-two counterexample", n, rows))
        for v in range(n):
            if rows[leaf] & (1 << v):
                continue
            rows[leaf] |= 1 << v
            rows[v] |= 1 << leaf
            extend(rows, depth + 1)
            rows[leaf] ^= 1 << v
            rows[v] ^= 1 << leaf

    seen = set()
    labelled = 0
    for tree in nx.nonisomorphic_trees(n):
        shape, automorphisms = tree_type_and_automorphisms(tree)
        if shape in seen:
            raise ValueError("repeated tree class")
        seen.add(shape)
        labelled += factorial(n) // automorphisms
        rows = [sum(1 << v for v in tree[u]) | (1 << u) for u in range(n)]
        extend(rows, 0)
    if labelled != n ** (n - 2):
        raise ValueError(("tree catalogue does not cover Cayley's count", n, labelled))
    return {"n": n, "dominating_set_size": k, "tree_classes": len(seen),
            "labelled_trees": labelled, "visited_by_depth": [visits[d] for d in sorted(visits)],
            "witness_found_by_depth": [pruned[d] for d in sorted(visits)],
            "minimum_degree_two_failures": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = [check(n) for n in (12, 14)]
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check and json.loads(receipt.read_bytes()) != result:
        raise ValueError("stored domination receipt differs")
    for case in result:
        print(case["n"], case["tree_classes"], case["labelled_trees"],
              sum(case["visited_by_depth"]), case["minimum_degree_two_failures"])
