"""Check the partial domination bound for both thirteen-degree neighbourhood cases."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import factorial, prod
from pathlib import Path

import networkx as nx


CASES = {13: (4, range(3, 9)), 11: (3, range(4, 8))}


@lru_cache(None)
def size(tree):
    return 1 + sum(size(t) for t in tree)


def ordered(trees):
    return tuple(sorted(trees, key=lambda t: (size(t), t)))


def inventory(n, mark_counts):
    by_marks = {a: set() for a in mark_counts}
    for graph in nx.nonisomorphic_trees(n + 1):
        @lru_cache(None)
        def branch(u, parent):
            return ordered(branch(v, u) for v in graph[u] if v != parent)
        for u, d in graph.degree():
            if d in by_marks:
                by_marks[d].add(branch(u, None))
    return by_marks


@lru_cache(None)
def automorphisms(tree):
    return (prod(automorphisms(branch) for branch in tree)
            * prod(factorial(count) for count in Counter(tree).values()))


def forest_rows(n, forest):
    a = len(forest)
    rows = [(1 << a) - 1] * a + [1 << i for i in range(a, n)]
    indices = iter(range(a, n))
    def attach(u, tree):
        for branch in tree:
            v = next(indices)
            rows[u] |= 1 << v
            rows[v] |= 1 << u
            attach(v, branch)
    for u, tree in enumerate(forest):
        attach(u, tree)
    if next(indices, None) is not None:
        raise ValueError("wrong number of forest vertices")
    return rows


def witness_table(n, k):
    masks = [sum(1 << v for v in s) for s in combinations(range(n), k)]
    containing = [sum(1 << i for i, mask in enumerate(masks) if mask >> u & 1)
                  for u in range(n)]
    hits = [0] * (1 << n)
    for mask in range(1, len(hits)):
        bit = mask & -mask
        hits[mask] = hits[mask - bit] | containing[bit.bit_length() - 1]
    return masks, hits


def check(n, k, a, forests, masks, hits, audit):
    labelled = sum(factorial(a) * factorial(n-a) // automorphisms(f) for f in forests)
    if labelled != a * n ** (n-a-1):
        raise ValueError(("rooted forest catalogue incomplete", a, labelled))
    visits = witnesses = 0
    def extend(rows):
        nonlocal visits, witnesses
        visits += 1
        targets = rows[a:]
        candidates = hits[targets[0]]
        for row in targets[1:]:
            candidates &= hits[row]
            if not candidates:
                break
        if candidates:
            witnesses += 1
            if audit:
                # Re-read the selected vertices and test each required closed neighbourhood.
                mask = masks[(candidates & -candidates).bit_length() - 1]
                if mask.bit_count() != k or any(not row & mask for row in targets):
                    raise ValueError(("invalid domination witness", rows, mask))
            return

        needs = [v for v in range(a, n) if rows[v].bit_count() <= 2]
        if needs:
            centres = needs[:1]  # minimum required graph degree is two
        else:
            twos = [v for v in range(a, n) if rows[v].bit_count() == 3]
            if len(twos) > 2:
                centres = twos[:3]  # at least one must gain an edge
            elif n == 11:
                low = [v for v in range(a, n) if rows[v].bit_count() <= 4]
                if len(low) <= 5:
                    raise ValueError(("undominated admissible completion", rows))
                centres = low[:6]
            else:
                raise ValueError(("undominated admissible completion", rows))
        for u in centres:
            for v in range(n):
                if rows[u] >> v & 1:
                    continue
                rows[u] |= 1 << v
                rows[v] |= 1 << u
                extend(rows)
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u

    for forest in sorted(forests):
        extend(forest_rows(n, forest))
    return {"order": n, "witness_size": k, "marks": a, "forest_types": len(forests), "labelled_forests": labelled,
            "visited": visits, "pruned_with_witness": witnesses, "failures": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-witnesses", action="store_true")
    parser.add_argument("--order", type=int, choices=CASES)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.save and args.order:
        parser.error("--save requires the full run")
    results = {}
    for n in ([args.order] if args.order else CASES):
        k, mark_counts = CASES[n]
        masks, hits = witness_table(n, k)
        candidates = inventory(n, mark_counts)
        results[str(n)] = []
        for a in mark_counts:
            record = check(n, k, a, candidates[a], masks, hits, args.audit_witnesses)
            print(record, flush=True)
            results[str(n)].append(record)
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check:
        expected = json.loads(receipt.read_bytes())
        if args.order:
            expected = {str(args.order): expected[str(args.order)]}
        if expected != results:
            raise ValueError("stored forest enumeration receipt differs")
