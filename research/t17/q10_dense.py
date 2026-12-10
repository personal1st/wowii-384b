"""Certify the degree-ten branches with maximum triangle count 31 through 34."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import factorial, prod
from pathlib import Path


def cycles(n, least=3):
    """Orders of disjoint cycle components in a 2-regular graph."""
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for rest in cycles(n-k, k):
            yield (k,) + rest


def join_path(rows, path):
    new = list(rows)
    for u, v in zip(path, path[1:]):
        new[u] |= 1 << v
        new[v] |= 1 << u
    return tuple(new)


def canonical(rows):
    """Individualize and refine a degree partition; return code and |Aut|."""
    parts = {}
    for i, r in enumerate(rows):
        parts.setdefault(r.bit_count(), []).append(i)

    def visit(cells):
        while True:
            masks = [sum(1 << i for i in c) for c in cells]
            new = []
            for c in cells:
                groups = {}
                for i in c:
                    profile = tuple((rows[i] & m).bit_count() for m in masks)
                    groups.setdefault(profile, []).append(i)
                new.extend(groups[p] for p in sorted(groups))
            if len(new) == len(cells):
                break
            cells = new
        for index, c in enumerate(cells):
            if len(c) <= 1:
                continue
            branches = []
            for v in c:
                rest = [w for w in c if w != v]
                branches.append(visit(cells[:index]+[[v], rest]+cells[index+1:]))
            least = min(code for code, _ in branches)
            return least, sum(count for code, count in branches if code == least)
        order = [c[0] for c in cells]
        code = 0
        for i, v in enumerate(order):
            for u in order[:i]:
                code = 2*code + (rows[v] >> u & 1)
        return code, 1

    return visit([parts[d] for d in sorted(parts)])


def decode(code, n):
    rows = [0]*n
    for i in reversed(range(n)):
        for j in reversed(range(i)):
            if code & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            code >>= 1
    return tuple(rows)


@cache
def graphs(n, excess):
    """Return canonical codes and automorphism orders for e=n+excess."""
    if excess == 0:
        out = {}
        for sizes in cycles(n):
            rows = (0,)*n
            start = 0
            for size in sizes:
                rows = join_path(rows, [*range(start, start+size), start])
                start += size
            code, aut = canonical(rows)
            out[code] = aut
        return out
    out = {}
    for m in range(3, n+1):
        for base in graphs(m, excess-1):
            rows = decode(base, m) + (0,)*(n-m)
            for u in range(m):
                for v in range(u, m):
                    if u == v and n-m < 2:
                        continue
                    if m == n and rows[u] >> v & 1:
                        continue
                    path = [u, *range(m, n), v]
                    code, aut = canonical(join_path(rows, path))
                    out[code] = aut
    return out


@cache
def degree_realisations(degrees):
    """Count labelled graphs whose specified vertices have these degrees."""
    if not degrees:
        return 1
    d, *rest = degrees
    if d < 0 or max(degrees) >= len(degrees) or sum(degrees) % 2:
        return 0
    total = 0
    for chosen in combinations(range(len(rest)), d):
        updated = rest.copy()
        for i in chosen:
            updated[i] -= 1
        total += degree_realisations(tuple(sorted(updated)))
    return total


def degree_sequences(n, total, lo=2):
    if n == 0:
        if total == 0:
            yield ()
        return
    for d in range(lo, min(9, total//n)+1):
        for tail in degree_sequences(n-1, total-d, d):
            yield (d,) + tail


def labelled_mass(m):
    return sum(factorial(10)//prod(factorial(k) for k in Counter(d).values())
               * degree_realisations(d) for d in degree_sequences(10, 2*m))


def retained_sets(cone, size):
    masks = (sum(1 << i for i in s) for s in combinations(range(len(cone)), size))
    return [k for k in masks if all(k >> i & 1 or (row & k).bit_count() >= 2
                                   for i, row in enumerate(cone))]


def edge_count(rows, mask):
    return sum((row & mask).bit_count() for i, row in enumerate(rows) if mask >> i & 1)//2


def classify(missing):
    n = len(missing)
    full = (1 << n)-1
    j = [full ^ (1 << i) ^ row for i, row in enumerate(missing)]
    cone = [row | (1 << n) for row in j] + [full]
    if any((a & b).bit_count() > 7 for a, b in combinations(cone, 2)):
        return "eight_common_neighbours", None
    retained = retained_sets(cone, 3)
    if not retained:
        raise ValueError("no retained triple; exterior degree bound unavailable")
    uncovered = sum(1 << i for i in range(n) if not any(k >> i & 1 for k in retained))
    options = []
    for a in range(1, full+1):
        if any((a & k).bit_count() >= 2 for k in retained):
            continue
        cost = edge_count(j, a)
        if cost:
            options.append((cost, a))
    # An exterior edge can only touch uncovered base vertices. Both endpoints
    # gain the same number of common contacts in addition to their own cost.
    edge_labels = set()
    if edge_count(j, uncovered):
        contacts = [a for a in range(full+1) if a & uncovered == a]
        for a, b in combinations(contacts, 2):
            shared = (a & b).bit_count()
            x, y = edge_count(j, a)+shared, edge_count(j, b)+shared
            if x > 0 and y > 0 and x != y:
                edge_labels.update((x, y))
    labels = {cost for cost, _ in options} | edge_labels
    special = None
    if uncovered:
        special = dict(uncovered=[i for i in range(n) if uncovered >> i & 1],
                       edge_labels=sorted(edge_labels), possible_labels=sorted(labels))
    if len(labels) < 5:
        return "fewer_than_five_labels", special
    if edge_labels:
        raise ValueError("possible matching edge after label filter")
    quads = retained_sets(cone, 4)
    choices = sorted({(cost, sum(1 << i for i, k in enumerate(quads) if (k & a).bit_count() >= 2))
                      for cost, a in options})

    def search(count, previous, used):
        if count == 5:
            return True
        return any(search(count+1, cost, used|hits) for cost, hits in choices
                   if cost > previous and not (used & hits))

    if search(0, 0, 0):
        raise ValueError("five distinct compatible isolate labels survive")
    return "incompatible_quadruples", special


def audit(maximum):
    edges = 45-maximum
    shapes = graphs(10, edges-10)
    mass = sum(factorial(10)//aut for aut in shapes.values())
    if mass != labelled_mass(edges):
        raise ValueError(("incomplete catalogue", maximum, mass))
    classes = {}
    special = {}
    for code in sorted(shapes):
        # graph6 uses 45 upper-triangle bits for a ten-vertex graph and
        # three low zero padding bits in the final six-bit character.
        name = "I" + "".join(chr(63 + ((code << 3) >> d & 63)) for d in range(42, -1, -6))
        reason, detail = classify(decode(code, 10))
        classes.setdefault(reason, []).append(name)
        if detail is not None:
            special[name] = detail
    stats = {key: len(names) for key, names in classes.items()}
    print(f"M={maximum}: {len(shapes)} classes, {mass:,} labelled graphs, {stats}", flush=True)
    return dict(labelled_complements=mass, classes=len(shapes), counts=stats,
                complements_by_reason=classes, incompletely_covered_bases=special)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--save", action="store_true")
    args = parser.parse_args()
    report = {str(m): audit(m) for m in (34, 33, 32, 31)}
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and json.loads(receipt.read_bytes()) != report:
        raise ValueError("stored dense degree-ten receipt differs")
