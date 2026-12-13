"""Check the degree-twelve maximum-29 branch by two cone and two exterior searches."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from q10_dense import decode
from q11_census import edge_count
from q12_cone import canonical_code, codes_from, make_sides
from q12_exterior import BASE, Retained
from q12_m30 import attachments


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def read_bases(engine, target, sources, expected):
    inputs, order = map(int, run(engine, target, *sources).split())
    rows = [tuple(map(int, line.split())) for line in target.read_bytes().splitlines()]
    if inputs != expected or len(rows) != order or rows != sorted(set(rows)):
        raise ValueError(('incomplete catalogue', target, inputs, expected, len(rows), order))
    return rows


def rank_ok(j):
    labels = sorted(row.bit_count() + edge_count(j, row) for row in j)
    return all(t <= 17 + i for i, t in enumerate(labels))


def check_cones(bases):
    four = Retained(4)
    codes = set()
    for j in bases:
        if len(j) != 12 or sum(x.bit_count() for x in j) != 58:
            raise ValueError(('invalid base size', j))
        if any(not 1 <= r.bit_count() <= 7 for r in j):
            raise ValueError(('invalid degree', j))
        cone = [r | 4096 for r in j] + [BASE]
        if any((r & s).bit_count() > 7 for r, s in combinations(cone, 2)):
            raise ValueError(('eight common neighbours', j))
        if four.good(cone):
            raise ValueError(('four retained in cone', j))
        codes.add(canonical_code(j))
    if len(codes) != len(bases):
        raise ValueError('isomorphic catalogue entries')
    return sha256(''.join(f'{c}\n' for c in sorted(codes)).encode('ascii')).hexdigest()


def verify_streams(raw, ranks, sources, report, bases):
    """Check both uncompressed streams without the C++ canonizer."""
    first = codes_from(raw, ranks)
    if first != {canonical_code(j) for j in bases}:
        raise ValueError('Python and C++ disagree on the rooted stream')
    second = set()
    for d, path in zip((4, 5), sources, strict=True):
        second |= codes_from(path, report[d]['survivors'])
    if first != {c for c in second if rank_ok(decode(c, 12))}:
        raise ValueError('Python comparison of the two raw streams failed')
    print('Python independently checked both raw streams', flush=True)


def catalogues(rooted, alternate, engine, directory, python_canon):
    sides = directory / 'sides.txt'
    make_sides(sides)
    raw = directory / 'raw.txt'
    complete, triples, fours, ranks = map(int, run(rooted, '29', sides, raw).split())
    first = directory / 'first.txt'
    bases = read_bases(engine, first, [raw], ranks)
    print(f'{ranks} rooted inputs give {len(bases)} classes', flush=True)

    report = {}
    for line in run(alternate, directory / 'other', '29').splitlines():
        degree, m, tested, survivors = map(int, line.split())
        if m != 29 or degree in report:
            raise ValueError(('unexpected audit branch', line))
        report[degree] = dict(tested=tested, survivors=survivors)
    if set(report) != {4, 5}:
        raise ValueError(('incomplete audit', report))
    sources = [directory / f'other-{d}-29.txt' for d in (4, 5)]
    total = sum(r['survivors'] for r in report.values())
    other = read_bases(engine, directory / 'second.txt', sources, total)
    valid = [j for j in other if rank_ok(j)]
    if valid != bases:
        raise ValueError('two generation routes disagree after the rank test')
    print(f'{total} audit inputs give {len(other)} classes before the rank test', flush=True)
    if python_canon:
        verify_streams(raw, ranks, sources, report, bases)
    receipt = dict(rooted_complete=complete, after_triples=triples, after_fours=fours,
                   after_label_bound=ranks, attachment_first={str(d): report[d] for d in (4, 5)},
                   audit_classes_before_rank=len(other), base_count=len(bases),
                   base_sha256=check_cones(bases))
    return bases, first, receipt


def classify(j, five, six, counts):
    cone = [r | 4096 for r in j] + [BASE]
    support = five.good(cone)
    if not support:
        raise ValueError(('missing supported five-set', j))
    good = six.good(cone)
    initial = [r.bit_count() + edge_count(j, r) for r in j]
    kinds = Counter()
    for labels, masks, matched in attachments(j, support, five):
        kinds['single_edge' if matched else 'no_edges'] += 1
        a, b, c = masks
        ab = six.two[a] & six.two[b]
        single = six.one[a | b] if matched else six.two[a] | six.two[b]
        if good & (ab | (single & six.two[c])):
            kinds['six'] += 1
            continue
        totals = [29, *labels]
        for i, label in enumerate(initial):
            for mask in masks:
                if mask >> i & 1:
                    label += (j[i] & mask).bit_count()
            if matched and (a & b) >> i & 1:
                label += 1
            totals.append(label)
        if len(set(totals)) == 16:
            raise ValueError(('surviving counts', j, masks, matched, totals))
        kinds['repeated'] += 1
    if kinds:
        counts['bases_with_contacts'] += 1
    if kinds['repeated']:
        counts['bases_needing_counts'] += 1
    counts.update(kinds)


def evaluate(rooted, alternate, engine, directory, python_canon):
    bases, first, receipt = catalogues(rooted, alternate, engine, directory, python_canon)
    direct, *histogram = run(engine, '--direct', first).splitlines()
    order, isolated, matched, deleted = map(int, direct.split())
    maxima = {m: int(freq) for m, freq in (s.split() for s in histogram)}
    if order != len(bases) or maxima.get('29', 0) != deleted:
        raise ValueError(('independent checks did not cover all inputs', direct, maxima))
    print(f'All counts distinct, by maximum: {maxima}', flush=True)
    five, six = Retained(5), Retained(6)
    counts = Counter()
    for j in bases:
        classify(j, five, six, counts)
    if (counts['no_edges'], counts['single_edge']) != (isolated, matched):
        raise ArithmeticError('independent exterior totals differ')
    if counts['six'] + counts['repeated'] != isolated + matched:
        raise ArithmeticError('incomplete exterior classification')
    receipt['exterior'] = dict(counts)
    receipt['direct'] = dict(distinct_by_maximum=maxima, maximum_29_nine_deleted=deleted)
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rooted', type=Path, help='compiled q12_cone.cpp')
    parser.add_argument('alternate', type=Path, help='compiled q12_cone_audit.cpp')
    parser.add_argument('engine', type=Path, help='compiled q12_m29_audit.cpp')
    parser.add_argument('--python-canon', action='store_true',
                        help='also canonize all raw input rows in Python (slow)')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--check', action='store_true')
    modes.add_argument('--save', action='store_true')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        result = evaluate(args.rooted.resolve(), args.alternate.resolve(), args.engine.resolve(),
                          Path(directory), args.python_canon)
    path = Path(__file__).with_suffix('.json')
    if args.save:
        path.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
    if args.check and result != json.loads(path.read_bytes()):
        raise ValueError('stored degree-twelve M=29 receipt differs')
    print(json.dumps(result, indent=2))
