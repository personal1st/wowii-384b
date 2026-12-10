"""Certify the partial-domination lemma by five SAT instances on eight vertices."""
import argparse
import subprocess
from itertools import combinations
from pathlib import Path

from q11_sat_tail import CNF


def encode(k):
    cnf = CNF()
    vertices = tuple(range(8))
    targets = tuple(range(k))
    edge = {pair: cnf.fresh() for pair in combinations(vertices, 2)}

    def adjacent(i, j):
        return edge[tuple(sorted((i, j)))]

    previous = None
    for t in targets:
        neighbours = [w for w in vertices if w != t]
        row = [adjacent(t, w) for w in neighbours]
        for skip in range(7):
            cnf.clauses.append(tuple(row[:skip]+row[skip+1:]))  # degree at least two
        triangle = [cnf.all((adjacent(t, a), adjacent(t, b), adjacent(a, b)))
                    for a, b in combinations(neighbours, 2)]
        counts = cnf.thresholds(row + triangle)
        if previous is not None:
            for index, threshold in enumerate(previous):
                next_threshold = counts[index+1] if index+1 < len(counts) else -1
                cnf.clauses.append((-threshold, next_threshold))
        previous = counts

    # A nonempty subset of targets must have a boundary edge; an isolated
    # component contained in the target side would violate this equivalence.
    for size in range(1, k+1):
        for chosen in combinations(targets, size):
            side = set(chosen)
            cnf.clauses.append(tuple(adjacent(u, v) for u in chosen for v in vertices if v not in side))

    # Every pair must miss some target, even after accounting for pair members.
    for a, b in combinations(vertices, 2):
        cnf.clauses.append(tuple(cnf.all((-adjacent(t, a), -adjacent(t, b)))
                                 for t in targets if t not in (a, b)))
    return cnf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    bases = []
    for k in range(3, 8):
        base = args.out / f'targets-{k}'
        cnf, proof = base.with_suffix('.cnf'), base.with_suffix('.lrat')
        formula = encode(k)
        cnf.write_bytes(formula.dimacs())
        result = subprocess.run([str(args.solver.resolve()), '-q', '--lrat', str(cnf), str(proof)],
                                capture_output=True, text=True)
        if result.returncode != 20:
            raise ValueError((k, result.stdout, result.stderr))
        print(f'k={k}: UNSAT, {formula.n} variables, {len(formula.clauses)} clauses', flush=True)
        bases.append(str(base))
    replay = Path(__file__).with_name('Q11DegreeCertificate.lean')
    subprocess.run(['lake', 'env', 'lean', '--run', str(replay), *bases], check=True)


if __name__ == '__main__':
    main()
