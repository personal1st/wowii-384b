"""Verify the four exterior vertices for every remaining rooted catalogue class."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from q10_dense import decode, edge_count


def possible_contacts(neighbours, remaining):
    """Each allowed contact set is a clique of pairwise compatible base vertices."""
    yield 0
    while remaining:
        first = remaining & -remaining
        remaining ^= first
        rest = remaining & neighbours[first.bit_length()-1]
        for tail in possible_contacts(neighbours, rest):
            yield first | tail


def retained(cone, sizes):
    for k in sizes:
        if all(k >> v & 1 or (row & k).bit_count() >= 2 for v, row in enumerate(cone)):
            yield k


def classify(code, fours, fives):
    f = decode(code, 11)
    j = [2047 ^ (1 << v) ^ row for v, row in enumerate(f)]
    cone = [row | 2048 for row in j] + [2047]
    supports = list(retained(cone, fours))
    if not supports:
        raise ValueError(("no retained four-set", code))
    uncovered = 2047
    for k in supports:
        uncovered &= ~k
    compatible = [0]*11
    for x, y in combinations(range(11), 2):
        pair = (1 << x) | (1 << y)
        if (cone[x] & cone[y]).bit_count() >= 7:
            continue
        # The two ends of an exterior edge could touch only uncovered vertices.
        # Unequal triangle counts would require a J edge in one contact set.
        if uncovered & pair == pair and j[x] >> y & 1:
            raise ValueError(("exterior edge still possible", code, x, y))
        if all(k & pair != pair for k in supports):
            compatible[x] |= 1 << y
            compatible[y] |= 1 << x
    by_label = {}
    for a in possible_contacts(compatible, 2047):
        label = edge_count(j, a)
        if label:
            by_label.setdefault(label, []).append(a)
    if len(by_label) < 4:
        return len(by_label), None

    # Two isolates cannot both be deletable with the same retained five-set.
    # A label pair is compatible if SOME choices of masks avoid this clash.
    five = list(retained(cone, fives))
    hits = {t: {sum(1 << i for i, k in enumerate(five) if (k & a).bit_count() >= 2)
                for a in masks} for t, masks in by_label.items()}
    compatible_pairs = {pair for pair in combinations(sorted(hits), 2)
                        if any(not (a & b) for a in hits[pair[0]] for b in hits[pair[1]])}
    joint = []
    for labels in combinations(sorted(hits), 4):
        if all(p in compatible_pairs for p in combinations(labels, 2)):
            joint.append(list(labels))
            for selected in product(*(hits[t] for t in labels)):
                if all(not (a & b) for a, b in combinations(selected, 2)):
                    raise ValueError(("four simultaneous contact choices survive", code, labels))
    return len(by_label), joint


def check():
    source = json.loads(Path(__file__).with_name("q11_cover.json").read_bytes())["cases"]
    fours, fives = ([sum(1 << x for x in s) for s in combinations(range(12), n)] for n in (4, 5))
    cases = {}
    for maximum, record in source.items():
        histogram = Counter()
        five_codes = []
        joint_choices = {}
        for code in record["complement_codes"]:
            labels, joint = classify(code, fours, fives)
            histogram[labels] += 1
            if joint is not None:
                five_codes.append(code)
            if joint:
                joint_choices[str(code)] = joint
        cases[maximum] = {"outside_label_counts": {str(t): histogram[t] for t in sorted(histogram)},
                          "five_kept_codes": sorted(five_codes), "joint_label_tests": joint_choices}
        print(f"M={maximum}: {sum(histogram.values())} cones, {len(five_codes)} need five kept")
    return {"cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--save", action="store_true")
    flags.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = check()
    path = Path(__file__).with_suffix(".json")
    if args.save:
        path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check and report != json.loads(path.read_bytes()):
        raise ValueError("stored exterior receipt differs")
