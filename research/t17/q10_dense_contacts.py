"""Recheck the dense degree-ten cases by forbidden tuples and contact compatibility."""
from collections import Counter
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path


def labelled_mass(m):
    """Inclusion-exclusion over selected vertices of degree zero or one."""
    total = 0
    for k in range(11):
        other = 10-k
        outside_edges = comb(other, 2)
        for r in range(k//2 + 1):
            # Internal edges form an r-edge matching. Each remaining selected
            # vertex can either be isolated or choose one of the other vertices.
            matches = factorial(k) // (factorial(k-2*r)*factorial(r)*2**r)
            for s in range(k-2*r+1):
                if 0 <= m-r-s <= outside_edges:
                    total += ((-1)**k * comb(10, k) * matches * comb(k-2*r, s)
                              * other**s * comb(outside_edges, m-r-s))
    return total


def bits(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length()-1
        mask ^= lowest


def read_missing(code):
    chunks = [ord(c) - 63 for c in code]
    if len(chunks) != 9 or chunks[0] != 10 or not all(0 <= x < 64 for x in chunks) or chunks[-1] & 7:
        raise ValueError(("invalid ten-vertex graph6", code))
    value = 0
    for chunk in chunks[1:]:
        value = (value << 6) | chunk
    return [{v for v in range(10) if v != u and
             value >> (47 - max(u, v)*(max(u, v)-1)//2 - min(u, v)) & 1}
            for u in range(10)]


def subset_mask(vertices):
    return sum(1 << v for v in vertices)


class ConeSets:
    def __init__(self, size):
        self.size = size
        sets = [subset_mask(k) for k in combinations(range(11), size)]
        self.all = (1 << len(sets)) - 1
        self.member = [sum(1 << j for j, s in enumerate(sets) if s & (1 << v)) for v in range(11)]
        self.contains = {}
        for subset in combinations(range(10), size - 1):
            family = self.all
            for v in subset:
                family &= self.member[v]
            self.contains[subset] = family
        self.hits_twice = [sum(1 << j for j, s in enumerate(sets) if (s & a).bit_count() >= 2)
                           for a in range(1024)]

    def supported(self, missing):
        # A discarded cone vertex vetoes a set when all but at most one of
        # its members are missing neighbours. The apex vetoes no set.
        available = self.all
        for u, absent in enumerate(missing):
            for subset in combinations(sorted(absent), self.size - 1):
                available &= self.member[u] | ~self.contains[subset]
        return available


def has_five_clique(options):
    # Two isolates cannot have equal labels, nor may the same four-point
    # retained set support both of their deletions.
    labels = [label for label, _ in options]
    neighbours = [sum(1 << j for j, (other, veto) in enumerate(options)
                      if j > i and label != other and hits & veto == 0)
                  for i, (label, hits) in enumerate(options)]

    def clique(candidates, need):
        if not need:
            return True
        if len({labels[i] for i in bits(candidates)}) < need:
            return False
        return any(clique(candidates & neighbours[i], need-1) for i in bits(candidates))

    return clique((1 << len(options)) - 1, 5)


def classify(rows, triples, quadruples):
    cone = [set(range(11)) - absent - {u} for u, absent in enumerate(rows)]
    cone.append(set(range(10)))
    if any(len(cone[u] & cone[v]) >= 8 for u, v in combinations(range(11), 2)):
        return "eight_common_neighbours", []
    supported = triples.supported(rows)
    if not supported:
        raise ValueError("no internal triple can supply eight deletions")
    uncovered = [u for u in range(10) if triples.member[u] & supported == 0]
    adjacency = [subset_mask(row) for row in cone]
    labels = [0] * 1024
    for a in range(1, 1024):
        lowest = a & -a
        labels[a] = labels[a-lowest] + (adjacency[lowest.bit_length()-1] & (a-lowest)).bit_count()
    isolate_masks = [a for a in range(1024) if labels[a] and not triples.hits_twice[a] & supported]
    unrepresented = subset_mask(uncovered)
    contacts = [a for a in range(1024) if not a & ~unrepresented]
    edge_choices = []
    for a, b in combinations(contacts, 2):
        common = (a & b).bit_count()
        p, q = labels[a]+common, labels[b]+common
        if p and q and p != q:
            edge_choices.append((a, b, p, q))
    possible = {labels[a] for a in isolate_masks} | {v for choice in edge_choices for v in choice[2:]}
    if len(possible) < 5:
        return "fewer_than_five_labels", edge_choices
    if edge_choices:
        raise ValueError(("unexcluded matching edge", edge_choices))
    available = quadruples.supported(rows)
    options = sorted({(labels[a], quadruples.hits_twice[a] & available) for a in isolate_masks})
    if has_five_clique(options):
        raise ValueError("five compatible isolate masks")
    return "incompatible_quadruples", []


def main():
    receipt = json.loads(Path(__file__).with_name("q10_dense.json").read_bytes())
    triples, quads = ConeSets(3), ConeSets(4)
    exceptional = {}
    for maximum, entry in receipt.items():
        if labelled_mass(45-int(maximum)) != entry["labelled_complements"]:
            raise ValueError(("labelled mass mismatch", maximum))
        counts = Counter()
        seen = set()
        for claimed, codes in entry["complements_by_reason"].items():
            for code in codes:
                if code in seen:
                    raise ValueError(("duplicate graph6 key", code))
                seen.add(code)
                rows = read_missing(code)
                if min(map(len, rows)) < 2 or sum(map(len, rows)) != 2*(45-int(maximum)):
                    raise ValueError(("invalid missing graph", code))
                outcome, pairs = classify(rows, triples, quads)
                if outcome != claimed:
                    raise ValueError(("different classification", code, outcome, claimed))
                counts[outcome] += 1
                if pairs:
                    exceptional[maximum, code] = pairs
        if counts != entry["counts"] or sum(counts.values()) != entry["classes"]:
            raise ValueError(("unexpected census", maximum, counts))
        print(f"M={maximum}: {sum(counts.values())} classifications checked")
    if len(exceptional) != 1:
        raise ValueError(("unexpected number of matchings with possible endpoints", exceptional))
    (maximum, code), choices = next(iter(exceptional.items()))
    if maximum != "31" or choices != [(1, 3, 1, 2), (2, 3, 1, 2)]:
        raise ValueError(("exceptional matching contacts", code, choices))
    print("sole possible exterior edge:", code, choices)


if __name__ == "__main__":
    main()
