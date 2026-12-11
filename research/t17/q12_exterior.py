"""Extend a twelve-vertex neighbourhood by three exterior vertices."""
import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from q10_dense import decode
from q11_census import clique_masks, edge_count


BASE = (1 << 12) - 1
ORDER = range(12)


class Retained:
    """Bit i indexes a set of retained cone vertices, including the apex if chosen."""

    def __init__(self, size):
        sets = [sum(1 << u for u in subset) for subset in combinations(range(13), size)]
        self.full = (1 << len(sets)) - 1
        self.member = [sum(1 << i for i, s in enumerate(sets) if s >> u & 1)
                       for u in range(13)]
        self.two = [0] * (1 << 13)
        self.one = [0] * (1 << 13)
        for mask in range(1, 1 << 13):
            bit = mask & -mask
            tail = mask ^ bit
            hit = self.member[bit.bit_length() - 1]
            self.two[mask] = self.two[tail] | (hit & self.one[tail])
            self.one[mask] = self.one[tail] | hit

    def good(self, cone):
        out = self.full
        for u, neighbours in enumerate(cone):
            out &= self.member[u] | self.two[neighbours]
        return out


def classify(j, five, six):
    maximum = sum(row.bit_count() for row in j) // 2
    cone = [row | (1 << 12) for row in j] + [BASE]
    support = five.good(cone)
    if not support:
        raise ValueError('no supported five-set')
    # A supported five-set already deletes eight in the cone. An isolated
    # exterior vertex cannot meet it twice. A matched endpoint cannot even
    # meet it once, since the partner can be retained.
    uncovered = sum(1 << u for u in ORDER if not (support & five.member[u]))
    compatible = [0] * 12
    for u, v in combinations(ORDER, 2):
        if (cone[u] & cone[v]).bit_count() >= 7:
            continue
        pair = (1 << u) | (1 << v)
        if uncovered & pair == pair and j[u] >> v & 1:
            raise ValueError(('an exterior edge could distinguish its two ends', j, u, v))
        if not (support & five.member[u] & five.member[v]):
            compatible[u] |= 1 << v
            compatible[v] |= 1 << u

    # A matched pair would now have equal counts, both given by its common
    # base neighbours. Each of the three independent exterior vertices must
    # instead get its positive count from edges within its contact set.
    contacts = []
    for a in clique_masks(compatible, BASE):
        if a.bit_count() <= 7:
            count = edge_count(j, a)
            if 0 < count < maximum:
                contacts.append((count, a))
    label_count = len({t for t, _ in contacts})
    if label_count >= 3:
        supported_six = six.good(cone)
        for (t, a), (s, b), (p, c) in combinations(contacts, 3):
            if len({t, s, p}) < 3:
                continue
            ab = six.two[a] & six.two[b]
            ac = six.two[a] & six.two[c]
            bc = six.two[b] & six.two[c]
            if not supported_six & (ab | ac | bc):
                raise ValueError(('three distinct exterior counts survived', j, a, b, c))
    return uncovered.bit_count(), label_count


def evaluate():
    catalogue = json.loads(Path(__file__).with_name('q12_cone.json').read_bytes())['cases']
    five, six = Retained(5), Retained(6)
    report = {}
    for m in range(31, 36):
        codes = catalogue[str(m)]['base_codes']
        uncovered, labels = Counter(), Counter()
        six_needed = []
        for code in codes:
            j = decode(code, 12)
            if sum(row.bit_count() for row in j) != 2 * m:
                raise ValueError(('wrong maximum', m, code))
            u, t = classify(j, five, six)
            uncovered[str(u)] += 1
            labels[str(t)] += 1
            if t >= 3:
                six_needed.append(code)
        report[str(m)] = dict(bases=len(codes), uncovered=dict(sorted(uncovered.items())),
                              exterior_label_counts=dict(sorted(labels.items())),
                              six_retained_codes=sorted(six_needed))
        print(f'M={m}: {len(codes)} bases, {len(six_needed)} need six retained, 0 survivors')
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = evaluate()
    path = Path(__file__).with_suffix('.json')
    if args.save:
        path.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
    if args.check and result != json.loads(path.read_bytes()):
        raise ValueError('exterior receipt differs')
