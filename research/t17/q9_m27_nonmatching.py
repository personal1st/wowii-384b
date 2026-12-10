"""Verify the nonmatching six-vertex exteriors at a degree-nine maximum of 27."""

from collections import Counter
from itertools import combinations

from q9_m29_audit import decode, demand, keeping


def exterior_shape(rows):
    """Reduce a labelled nonmatching exterior to witnesses or to one named shape."""
    degrees = [row.bit_count() for row in rows]
    high = [x for x, degree in enumerate(degrees) if degree >= 2]
    leaves = [x for x, degree in enumerate(degrees) if degree == 1]
    if not high:
        return "matching"
    if any(not (rows[x] >> y & 1) for x, y in combinations(high, 2)):
        return "nonadjacent high vertices"
    if any(not (rows[x] >> y & 1) for x in high for y in leaves):
        return "nonadjacent high vertex and leaf"
    if leaves:
        demand(len(high) == 1 and len(leaves) == degrees[high[0]], "unexpected star")
        return f"star {len(leaves)}"
    demand(len(high) >= 3 and all(degrees[x] == len(high)-1 for x in high),
           "expected a clique and isolated vertices")
    return "triangle" if len(high) == 3 else "clique of order at least four"


def labelled_exteriors():
    pairs = list(combinations(range(6), 2))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        rows = [0] * 6
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1:
                rows[x] |= 1 << y
                rows[y] |= 1 << x
        counts[exterior_shape(rows)] += 1
    return counts


def distinct_leaf_labels(upper, occupied):
    # For a leaf with upper bound u we allow every integer in [1,u].
    # Assign the smallest unused label first in order of increasing u.
    used = set(occupied)
    for bound in sorted(upper):
        label = next((i for i in range(1, bound+1) if i not in used), None)
        if label is None:
            return False
        used.add(label)
    return True


def audit(codes):
    totals = Counter()
    exceptional = Counter()
    for code in codes:
        rows = decode(code)
        demand(sum(r.bit_count() for r in rows) == 54 and max(r.bit_count() for r in rows) < 8,
               ("wrong neighbourhood", code))
        costs = [sum((mask & row).bit_count() for i, row in enumerate(rows) if mask >> i & 1) // 2
                 for mask in range(512)]
        base = sorted(row.bit_count() + costs[row] for row in rows)
        if any(t > 18+i for i, t in enumerate(base)):
            continue
        totals["eligible"] += 1
        cone = [row | 512 for row in rows] + [511]
        if keeping(cone, 2):
            totals["retained pair"] += 1
            continue
        triples = keeping(cone, 3)
        demand(all(any(h >> i & 1 for h in triples) for i in range(9)), ("uncovered point", code))
        # A clique of bad pairs is exactly a mask meeting every good triple at most once.
        cliques = {a for a in range(1, 512) if all((a & h).bit_count() < 2 for h in triples)}
        omega = max(a.bit_count() for a in cliques)
        totals[f"bad-pair clique number {omega}"] += 1
        isolates = [a for a in cliques if costs[a] > 0]
        quads = keeping(cone, 4)
        quad_hits = {a: {h for h in quads if (h & a).bit_count() >= 2} for a in isolates}
        # If two isolated vertices qualify under the same quad, delete both
        # together with a high exterior vertex and the six unretained cone vertices.
        def isolate_sets(n):
            for masks in combinations(isolates, n):
                if len({costs[a] for a in masks}) == n and all(
                    quad_hits[a].isdisjoint(quad_hits[b]) for a, b in combinations(masks, 2)
                ):
                    yield masks

        # The triangle and the two-leaf star both have three exterior isolates.
        demand(next(isolate_sets(3), None) is None, ("three isolates", code))
        for m in range(3, 6):
            if m > omega:
                continue
            for pins in cliques:
                if pins.bit_count() != m:
                    continue
                pts = [i for i in range(9) if pins >> i & 1]
                upper = []
                for i in pts:
                    others = [v for v in pts if i != v]
                    allowed = sum(1 << j for j in range(9)
                                  if all(j != v and ((1 << j) | (1 << v)) in cliques for v in others))
                    upper.append(min(26, costs[allowed] + allowed.bit_count()))
                for masks in isolate_sets(5-m):
                    if not distinct_leaf_labels(upper, {costs[a] for a in masks}):
                        continue
                    exceptional[(code, m)] += 1
                    demand(any((h & pins).bit_count() + sum(h in quad_hits[a] for a in masks) >= 3
                               for h in quads), ("unresolved star", code, pins, masks))
    return totals, exceptional


if __name__ == "__main__":
    from q9_m27_catalogue import neighbourhoods

    exterior_counts = labelled_exteriors()
    demand(sum(exterior_counts.values()) == 32768 and exterior_counts["matching"] == 76,
           "six-vertex exterior catalogue")
    totals, exceptional = audit(neighbourhoods())
    demand(totals == {"eligible": 342, "retained pair": 72, "bad-pair clique number 1": 54,
                      "bad-pair clique number 2": 196, "bad-pair clique number 3": 6,
                      "bad-pair clique number 4": 14}, totals)
    demand(len(exceptional) == 3 and sum(exceptional.values()) == 20, exceptional)
    print("labelled exteriors by shape:", dict(sorted(exterior_counts.items())))
    print("eligible neighbourhoods by type:", dict(sorted(totals.items())))
    print("last quadruple check (neighbourhood, leaves):", dict(sorted(exceptional.items())))
    print("all nonmatching exteriors excluded")
