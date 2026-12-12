"""Rule out a twelve-degree maximum of 30 by two independent cone catalogues."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from q10_dense import decode
from q11_census import edge_count
from q12_cone import generate
from q12_exterior import BASE, Retained
from q12_exterior_audit import cone_rows, exterior_candidates, triangle_counts


def attachments(j, support, five):
    """Group the contacts of isolated points by triangle count."""
    singles = {}
    endpoints = []
    for mask in range(1 << 12):
        if support & five.two[mask]:
            continue
        count = edge_count(j, mask)
        if count:
            singles.setdefault(count, []).append(mask)
        if not support & five.one[mask]:
            endpoints.append((mask, count))
    for labels in combinations(singles, 3):
        for masks in product(*(singles[label] for label in labels)):
            yield labels, masks, False
    for (a, p), (b, q) in combinations(endpoints, 2):
        common = (a & b).bit_count()
        p, q = p + common, q + common
        if min(p, q) == 0 or p == q:
            continue
        for r, choices in singles.items():
            if r != p and r != q:
                for c in choices:
                    yield (p, q, r), (a, b, c), True


def extend(code, five, six, report):
    j = decode(code, 12)
    cone = [r | (1 << 12) for r in j] + [BASE]
    support = five.good(cone)
    if not support:
        raise ValueError(('no supported five-set', code))
    six_kept = six.good(cone)
    base_labels = [r.bit_count() + edge_count(j, r) for r in j]
    has_extension = False
    needs_labels = False
    for labels, masks, matched in attachments(j, support, five):
        has_extension = True
        report['one_edge' if matched else 'edgeless'] += 1
        a, b, c = masks
        # Keeping six in the cone leaves room to keep one exterior point.
        # A matched endpoint can count its partner if the other deletion is c.
        both = six.two[a] & six.two[b]
        either = six.one[a | b] if matched else six.two[a] | six.two[b]
        if six_kept & (both | (either & six.two[c])):
            report['six_kept'] += 1
            continue
        needs_labels = True
        report['count_check'] += 1
        seen = {30, *labels}
        for i, count in enumerate(base_labels):
            for mask in masks:
                if mask >> i & 1:
                    count += (j[i] & mask).bit_count()
            if matched and (a & b) >> i & 1:
                count += 1
            seen.add(count)
        if len(seen) == 16:
            raise ValueError(('surviving extension', code, labels, masks, matched))
    report['bases_with_extensions'] += has_extension
    report['bases_needing_counts'] += needs_labels


def direct_recount(codes):
    """Reconstruct full graphs independently before testing the maximum."""
    total = 0
    maxima = Counter()
    for code in codes:
        cone = cone_rows(code, 30)
        for a, b, c, matched in exterior_candidates(cone):
            total += 1
            counts = triangle_counts(cone, a, b, c, matched)
            if len(set(counts)) < 16:
                continue
            if max(counts) == 30:
                raise ValueError(('distinct counts with maximum 30', code, a, b, c, matched))
            maxima[max(counts)] += 1
    print(f'{total} reconstructions, distinct counts by maximum: {dict(maxima)}')
    if maxima != Counter({31: 12}):
        raise ArithmeticError(('unexpected independent extension counts', maxima))
    return total


def evaluate(generator, alternative, direct):
    with TemporaryDirectory() as directory:
        record = generate(generator, alternative, Path(directory), 30)['cases']['30']
    codes = record.pop('base_codes')
    record['base_count'] = len(codes)
    record['base_sha256'] = sha256(''.join(f'{c}\n' for c in codes).encode('ascii')).hexdigest()
    report = Counter()
    five, six = Retained(5), Retained(6)
    for code in codes:
        extend(code, five, six, report)
    total = report['edgeless'] + report['one_edge']
    if report['six_kept'] + report['count_check'] != total:
        raise ArithmeticError('incomplete exterior classification')
    if direct:
        # This replay uses only five retained vertices, reconstructs all sixteen
        # adjacency rows and recomputes all triangle counts from those rows.
        if direct_recount(codes) != total:
            raise ArithmeticError('independent exterior totals differ')
    record['exterior'] = dict(report)
    return record


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('generator', type=Path, help='compiled q12_cone.cpp')
    parser.add_argument('alternative', type=Path, help='compiled q12_cone_audit.cpp')
    parser.add_argument('--direct', action='store_true', help='also recount every full extension')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--check', action='store_true')
    modes.add_argument('--save', action='store_true')
    args = parser.parse_args()
    result = evaluate(args.generator.resolve(), args.alternative.resolve(), args.direct)
    receipt = Path(__file__).with_suffix('.json')
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
    if args.check and result != json.loads(receipt.read_bytes()):
        raise ValueError('stored M=30 receipt differs')
    print(json.dumps(result, indent=2))
