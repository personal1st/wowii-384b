"""Classify the 22-edge missing graphs by degree-profile SAT and check the survivor."""
import argparse
import hashlib
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from q11_degree_certificate import encode, profiles, write_dimacs


ORDER = 11
CODE = 4126411749340
VERTICES = tuple(range(ORDER))
PAIRS = tuple(combinations(VERTICES, 2))


def missing_graph():
    columns = [(a, b) for b in VERTICES for a in range(b)]
    rows = [set() for _ in VERTICES]
    for i, (a, b) in enumerate(columns):
        if CODE >> (54 - i) & 1:
            rows[a].add(b)
            rows[b].add(a)
    return rows


def orbit(rows):
    """All assignments of the 55 edge variables for this descending profile."""
    groups = {}
    for a in VERTICES:
        groups.setdefault(len(rows[a]), []).append(a)
    arrangements = [permutations(group) for _, group in sorted(groups.items(), reverse=True)]
    masks = set()
    for arrangement in product(*arrangements):
        order = [v for group in arrangement for v in group]
        masks.add(sum(1 << i for i, (a, b) in enumerate(PAIRS) if order[b] in rows[order[a]]))
    return sorted(masks)


def exterior(rows):
    apex = ORDER
    cone = [set(range(ORDER + 1)) - {v} - rows[v] for v in VERTICES] + [set(VERTICES)]
    def supported(keep):
        return all(v in keep or len(r.intersection(keep)) >= 2 for v, r in enumerate(cone))

    if sum(map(len, rows)) != 44 or any(not 3 <= len(r) <= 9 for r in rows):
        raise ValueError('the candidate complement has the wrong edge count or degrees')
    if any(len(cone[a] & cone[b]) > 7 for a, b in combinations(range(ORDER + 1), 2)):
        raise ValueError('the proposed survivor has eight common neighbours')
    if any(supported(k) for k in combinations(range(ORDER + 1), 3)):
        raise ValueError('the proposed survivor admits a retained triple')
    fours = [k for k in combinations(range(ORDER + 1), 4) if supported(k)]
    co_retained = {p for k in fours for p in combinations(k, 2)}
    missed = [p for p in PAIRS if p not in co_retained]
    if not set(VERTICES) <= {v for k in fours for v in k} or missed != [(0, 1)]:
        raise ValueError('the retained four-sets do not give the claimed pair cover')
    common = sorted(cone[0] & cone[1])
    if len(common) != 7 or apex not in common:
        raise ValueError('the uncovered pair lacks the claimed seven common neighbours')
    # Provide an explicit, short list of witnesses for the 54 co-retained pairs.
    remaining = set(PAIRS) - set(missed)
    cover = []
    while remaining:
        keep = max(fours, key=lambda k: len(remaining.intersection(combinations(k, 2))))
        covered = remaining.intersection(combinations(keep, 2))
        if not covered:
            raise ValueError('incomplete four-set witness list')
        cover.append(keep)
        remaining -= covered
    return {'supported_fours': len(fours), 'co_retained_pairs': len(PAIRS) - len(missed),
            'uncovered_pair': list(missed[0]), 'its_cone_common_neighbours': common,
            'four_point_cover': list(map(list, cover))}


def run_check(solver, directory, jobs):
    rows = missing_graph()
    control = exterior(rows)
    actual = tuple(sorted(map(len, rows), reverse=True))
    masks = orbit(rows)
    degrees_to_test = [tuple(3 + w for w in excess) for excess in profiles(11, 11, 6)]
    # Also derive the degree profiles by integer multisets to test the shared generator.
    reference = {tuple(reversed(d)) for d in combinations_with_replacement(range(3, 10), 11)
                 if sum(d) == 44}
    if set(degrees_to_test) != reference or len(degrees_to_test) != len(reference):
        raise ValueError('the two degree-profile generators disagree')
    directory.mkdir(parents=True, exist_ok=True)

    def solve(degrees):
        n, clauses = encode(degrees, test_all_triples=True)
        if degrees == (4,) * ORDER:
            # Relabel the four neighbours of vertex zero as 1,2,3,4.
            # For lexicographically ordered pairs these are variables 1 to 4.
            clauses.extend(([i] for i in range(1, 5)))
        if degrees == actual:
            for mask in masks:
                clauses.append([-(i + 1) if mask >> i & 1 else i + 1 for i in range(55)])
        base = directory / ('33-' + ''.join(map(str, degrees)))
        cnf = base.with_suffix('.cnf')
        proof = base.with_suffix('.lrat')
        write_dimacs(cnf, n, clauses)
        result = subprocess.run([str(solver), '-q', '--lrat', str(cnf), str(proof)],
                                capture_output=True, text=True)
        if result.returncode != 20:
            raise RuntimeError((str(base), result.stdout, result.stderr))
        print(base.name, 'UNSAT', proof.stat().st_size, flush=True)
        return {'degrees': list(degrees), 'clauses': len(clauses),
                'fixed_root_neighbours': [1, 2, 3, 4] if degrees == (4,) * ORDER else [],
                'blocked_labellings': len(masks) if degrees == actual else 0,
                'cnf_sha256': hashlib.sha256(cnf.read_bytes()).hexdigest()}, str(base)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        solved = list(pool.map(solve, degrees_to_test))
    check = Path(__file__).with_name('Q11DegreeCertificate.lean')
    subprocess.run(['lake', 'env', 'lean', '--run', str(check), *(base for _, base in solved)],
                   check=True)
    return {'maximum': 33, 'missing_graph_edges': 22, 'code': CODE,
            'surviving_degrees': list(actual), 'distinct_sorted_labellings': len(masks),
            'degree_multiplicities': dict(sorted(Counter(map(len, rows)).items())),
            'profiles': [record for record, _ in solved], 'exterior': control}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    result = run_check(args.solver.resolve(), args.out, args.jobs)
    raw = json.dumps(result, indent=2) + '\n'
    receipt = Path(__file__).with_suffix('.json')
    if args.save:
        receipt.write_text(raw, encoding='utf-8', newline='\n')
    if args.check and raw != receipt.read_text(encoding='utf-8'):
        raise RuntimeError('M=33 degree-profile or exterior receipt differs')


if __name__ == '__main__':
    main()
