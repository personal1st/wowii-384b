"""Independently encode the 20- or 21-edge, eleven-vertex missing graph as SAT."""
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import subprocess


def profiles(left, slots, cap):
    """Nonincreasing lists of excesses over the minimum degree three."""
    if not slots:
        if left == 0:
            yield ()
        return
    for value in range(min(cap, left), -1, -1):
        if left - value <= (slots - 1) * value:
            for rest in profiles(left - value, slots - 1, value):
                yield (value,) + rest


def encode(degrees, test_all_triples):
    vertices = range(len(degrees))
    pairs = list(combinations(vertices, 2))
    variables = {pair: i + 1 for i, pair in enumerate(pairs)}
    next_id = len(pairs)
    clauses = []

    def edge(a, b):
        return variables[min(a, b), max(a, b)]

    # At most d incident edges, and at most 10-d incident nonedges.
    for v, d in enumerate(degrees):
        row = [edge(v, w) for w in vertices if v != w]
        clauses.extend([-lit for lit in s] for s in combinations(row, d + 1))
        clauses.extend(combinations(row, len(row) - d + 1))

    # For every pair at least one chosen witness sees both ends.
    witness = {}
    for a, b in pairs:
        witnesses = []
        for w in vertices:
            if w == a or w == b:
                continue
            next_id += 1
            witnesses.append(next_id)
            witness[(a, b, w)] = next_id
            clauses.extend(([-next_id, edge(a, w)], [-next_id, edge(b, w)]))
        clauses.append(witnesses)

    if test_all_triples:
        # No pair can have more than six J-common neighbours among the
        # nine other base vertices (the apex gives one more in the cone).
        for a, b in pairs:
            other = [w for w in vertices if w not in (a, b)]
            for seven in combinations(other, 7):
                clauses.append([edge(v, w) for v in (a, b) for w in seven])

        # A retained base triple fails precisely when an outside vertex
        # is missing (in J) at least two of the three incident edges.
        for triple in combinations(vertices, 3):
            clauses.append([witness[a, b, w] for a, b in combinations(triple, 2)
                            for w in vertices if w not in triple])
    return next_id, clauses


def write_dimacs(path, n, clauses):
    with path.open('w', encoding='ascii', newline='\n') as target:
        target.write(f'p cnf {n} {len(clauses)}\n')
        for clause in clauses:
            target.write(' '.join(map(str, clause)) + ' 0\n')


def positive_control(solver, directory):
    # The M=33 rooted catalogue has this unique surviving complement.
    # Decode its col-major 55-bit upper triangle, then sort by degree.
    code = 4126411749340
    vertices = range(11)
    columns = [(a, b) for b in vertices for a in range(b)]
    edges = {pair for i, pair in enumerate(columns) if code & (1 << (54 - i))}
    rows = [{w for w in vertices if tuple(sorted((v, w))) in edges} for v in vertices]
    order = sorted(vertices, key=lambda v: len(rows[v]), reverse=True)
    n, clauses = encode([len(rows[v]) for v in order], test_all_triples=True)
    for variable, (a, b) in enumerate(combinations(order, 2), 1):
        clauses.append([variable if b in rows[a] else -variable])
    path = directory / '33-positive.cnf'
    write_dimacs(path, n, clauses)
    result = subprocess.run([str(solver), '-q', str(path)], capture_output=True, text=True)
    if result.returncode != 10:
        raise RuntimeError(('positive control should be SAT', result.stdout, result.stderr))
    values = {int(lit) for row in result.stdout.splitlines() if row.startswith('v ')
              for lit in row.split()[1:] if lit != '0'}
    if len(values) != n or {abs(v) for v in values} != set(range(1, n + 1)):
        raise RuntimeError('incomplete or inconsistent positive model')
    if not all(any(lit in values for lit in clause) for clause in clauses):
        raise RuntimeError('positive model fails a clause')
    if len(edges) != 22:
        raise RuntimeError('wrong complement for the M=33 control')
    return {'maximum': 33, 'complement_code': code, 'variables': n, 'clauses': len(clauses),
            'cnf_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'verified_model': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    solver = args.solver.resolve()
    cases = {}
    names = []
    for maximum in (35, 34):
        records = []
        for excess in profiles(2 * (55 - maximum) - 33, 11, 6):
            degrees = tuple(3 + w for w in excess)
            name = str(maximum) + '-' + ''.join(map(str, degrees))
            cnf = args.out / (name + '.cnf')
            proof = args.out / (name + '.lrat')
            n, clauses = encode(degrees, test_all_triples=(maximum == 34))
            write_dimacs(cnf, n, clauses)
            result = subprocess.run([str(solver), '-q', '--lrat', str(cnf), str(proof)],
                                    capture_output=True, text=True)
            if result.returncode != 20:
                raise RuntimeError((name, result.stdout, result.stderr))
            names.append(str(args.out / name))
            records.append({'degrees': list(degrees), 'clauses': len(clauses),
                            'cnf_sha256': hashlib.sha256(cnf.read_bytes()).hexdigest()})
            print(name, n, len(clauses), proof.stat().st_size, flush=True)
        cases[str(maximum)] = records
    cases['positive_control'] = positive_control(solver, args.out)
    verifier = Path(__file__).with_name('Q11DegreeCertificate.lean')
    subprocess.run(['lake', 'env', 'lean', '--run', str(verifier), *names], check=True)
    receipt = Path(__file__).with_suffix('.json')
    if args.save:
        receipt.write_text(json.dumps(cases, indent=2) + '\n', encoding='utf-8', newline='\n')
    if args.check and cases != json.loads(receipt.read_bytes()):
        raise RuntimeError('CNF degree-profile receipt differs')


if __name__ == '__main__':
    main()
