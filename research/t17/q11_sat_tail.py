"""Independent CaDiCaL extension test using only edges of the sixteen-vertex graph."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


class CNF:
    def __init__(self):
        self.n = 1
        self.clauses = [(1,)]  # literal 1 is true
        self.gates = {}
        self.incompatible = set()

    def fresh(self):
        self.n += 1
        return self.n

    def forbid_pair(self, a, b):
        pair = tuple(sorted((a, b)))
        if pair not in self.incompatible:
            self.incompatible.add(pair)
            self.clauses.append((-a, -b))

    def all(self, lits):
        key = tuple(sorted(set(lits) - {1}))
        if -1 in key or any(-x in key for x in key):
            return -1
        if not key:
            return 1
        if len(key) == 1:
            return key[0]
        if any(pair in self.incompatible for pair in combinations(key, 2)):
            return -1
        if key not in self.gates:
            v = self.fresh()
            self.gates[key] = v
            self.clauses.extend((-v, x) for x in key)
            self.clauses.append((v, *(-x for x in key)))
        return self.gates[key]

    def any(self, lits):
        return -self.all(-x for x in lits)

    def thresholds(self, terms):
        # Entry k says at least k selected triangles occur. Entry 0 is true.
        counts = [1]
        for term in terms:
            if term == -1:
                continue
            counts = [1] + [self.any((old, self.all((term, prev))))
                            for prev, old in zip(counts, counts[1:] + [-1])]
        return counts

    def dimacs(self):
        return (f'p cnf {self.n} {len(self.clauses)}\n' + ''.join(
            ' '.join(map(str, c)) + ' 0\n' for c in self.clauses)).encode('ascii')


CONE = tuple(range(12))
OUT = tuple(range(12, 16))


def encode(code):
    formula = CNF()
    adjacency = [[-1] * 16 for _ in range(16)]
    for u, v in combinations(range(16), 2):
        if v < 11:
            # Bits of F in descending significance: (0,1),(0,2),(1,2),...
            bit = 54 - v*(v-1)//2 - u
            literal = -1 if code >> bit & 1 else 1
        elif v == 11:
            literal = 1  # centre adjacent to all eleven base vertices
        elif u == 11:
            literal = -1  # all neighbours of the centre are already specified
        else:
            literal = formula.fresh()
        adjacency[u][v] = adjacency[v][u] = literal

    if sum(adjacency[u][v] == 1 for u, v in combinations(range(11), 2)) != 31:
        raise ValueError(('wrong M for tail', code))

    def supports(kept):
        return all(u in kept or sum(adjacency[u][v] == 1 for v in kept) >= 2 for u in CONE)

    # With these four kept, eight cone vertices are already removable. Any
    # exterior x must have at most one neighbour in the other seven kept.
    for kept in combinations(CONE, 4):
        if supports(kept):
            for x in OUT:
                live = [adjacency[x][v] for v in (*kept, *OUT) if adjacency[x][v] != -1]
                for a, b in combinations(live, 2):
                    formula.forbid_pair(a, b)

    # With these five kept, seven cone vertices are already removable. For
    # each x,y disallow the actual simultaneous deletion of those two points.
    for kept in combinations(CONE, 5):
        if not supports(kept):
            continue
        for x, y in combinations(OUT, 2):
            remaining = (*kept, *(v for v in OUT if v not in (x, y)))
            deletable = [formula.any(formula.all((adjacency[w][i], adjacency[w][j]))
                                     for i, j in combinations(remaining, 2)) for w in (x, y)]
            if -1 not in deletable:
                formula.clauses.append(tuple(-d for d in deletable))

    # Each triangle is literally its three edge bits. The four vertices may
    # be named so their distinct positive triangle counts strictly increase.
    previous = None
    for x in OUT:
        triangles = (formula.all((adjacency[x][u], adjacency[x][v], adjacency[u][v]))
                     for u, v in combinations(range(16), 2) if x not in (u, v))
        counts = formula.thresholds(triangles)
        formula.clauses.append((counts[1] if len(counts) > 1 else -1,))
        if previous is not None:
            for k, old in enumerate(previous):
                new = counts[k+1] if k+1 < len(counts) else -1
                formula.clauses.append((-old, new))
        previous = counts
    return formula


def verify_rup(clauses, path):
    """Check each LRAT addition using only the cited unit-propagation steps."""
    db = dict(enumerate(clauses, start=1))
    additions = 0
    last = len(db)
    with path.open(encoding='ascii') as inp:
        for line in inp:
            words = line.split()
            if words[1] == 'd':
                for cid in map(int, words[2:-1]):
                    db.pop(cid)
                continue
            cid = int(words[0])
            end = words.index('0')
            clause = tuple(map(int, words[1:end]))
            hints = list(map(int, words[end+1:-1]))
            if cid <= last or words[-1] != '0' or any(i <= 0 for i in hints):
                raise ValueError(('unexpected LRAT proof step', line))
            assignment = {-lit for lit in clause}
            contradiction = False
            for i in hints:
                current = db[i]
                left = [v for v in current if -v not in assignment]
                if not left:
                    contradiction = True
                    break
                if len(left) != 1 or left[0] in assignment:
                    raise ValueError(('not a unit propagation', cid, i, left))
                assignment.add(left[0])
            if not contradiction:
                raise ValueError(('proof did not derive contradiction', cid))
            db[cid] = clause
            last = cid
            additions += 1
            if not clause:
                return additions
    raise ValueError('no empty clause')


def archived_proofs(archive):
    proofs = {}
    for part in gzip.decompress(archive.read_bytes()).split(b'c cone '):
        if part:
            key, proof = part.split(b'\n', 1)
            code = int(key)
            if code in proofs:
                raise ValueError(('duplicate archived proof', code))
            proofs[code] = proof
    return proofs


def positive_control():
    """A weakened instance on the last cone has this explicit completion."""
    code = 39866027458543
    contacts = ({7, 8}, {6, 7, 8}, {3, 6, 7, 8}, {1, 2, 7, 8})
    neighbours = [set() for _ in range(16)]
    # Build the eleven-vertex complement from its bit string in column order.
    for present, (v, u) in zip(f'{code:055b}', ((v, u) for v in range(11) for u in range(v))):
        if present == '0':
            neighbours[u].add(v)
            neighbours[v].add(u)
    for v in range(11):
        neighbours[v].add(11)
        neighbours[11].add(v)
    for x, attached in zip(OUT, contacts):
        for v in attached:
            neighbours[x].add(v)
            neighbours[v].add(x)
    counts = [sum(b in neighbours[a] for a, b in combinations(neighbours[x], 2)) for x in OUT]
    possible = [0, 0]
    total = 0
    for removed in combinations(range(16), 9):
        kept = set(range(16)).difference(removed)
        if all(len(neighbours[x] & kept) >= 2 for x in removed):
            total += 1
            k = kept.intersection(CONE)
            if len(k) in (4, 5) and all(len(neighbours[u] & k) >= 2 for u in set(CONE)-k):
                possible[len(k)-4] += 1
    if (counts, possible, total) != ([1, 2, 5, 6], [0, 90], 416):
        raise ValueError(('positive control differs', counts, possible, total))


def main():
    here = Path(__file__).resolve().parent
    p = ArgumentParser(description=__doc__)
    p.add_argument('--solver', default='cadical')
    p.add_argument('--directory', type=Path, help='keep generated CNF and LRAT files')
    p.add_argument('--code', type=int, help='test a single M=31 cone')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--replay', action='store_true', help='verify the stored LRAT proofs without a solver')
    args = p.parse_args()
    positive_control()
    if args.code is not None and (args.save or args.check):
        p.error('choose either a single cone or a full receipt')
    data = json.loads((here/'q11_exterior.json').read_bytes())
    codes = [args.code] if args.code is not None else data['cases']['31']['five_kept_codes']
    if args.code is None and (len(codes) != 65 or len(set(codes)) != 65):
        raise ValueError('tail list differs in size')
    archive = here/'q11_sat_tail.lrat.gz'
    proofs = archived_proofs(archive) if args.replay else {}
    if args.replay and args.code is None and set(proofs) != set(codes):
        raise ValueError('incomplete proof bundle')
    results = {}
    with TemporaryDirectory() as tmp:
        directory = args.directory or Path(tmp)
        directory.mkdir(parents=True, exist_ok=True)
        for code in codes:
            cnf, proof = (directory/f'{code}.{ext}' for ext in ('cnf', 'lrat'))
            formula = encode(code)
            contents = formula.dimacs()
            cnf.write_bytes(contents)
            if args.replay:
                proof.write_bytes(proofs[code])
            else:
                run = subprocess.run([args.solver,'--plain','--lrat','--no-binary','-q',
                                      str(cnf),str(proof)], capture_output=True)
                if run.returncode != 20 or b's UNSATISFIABLE' not in run.stdout:
                    raise ValueError(('solver did not prove UNSAT',code,run.returncode,run.stdout,run.stderr))
            steps = verify_rup(formula.clauses, proof)
            if args.save:
                proofs[code] = proof.read_bytes().replace(b'\r\n', b'\n')
            print(code, formula.n, len(formula.clauses), steps, flush=True)
            results[str(code)] = {'variables': formula.n, 'clauses': len(formula.clauses),
                                  'cnf_sha256': sha256(contents).hexdigest()}
    receipt = here/'q11_sat_tail.json'
    if args.save:
        receipt.write_text(json.dumps(results, indent=2)+'\n', encoding='utf-8', newline='\n')
        bundle = b''.join(f'c cone {code}\n'.encode('ascii') + proofs[code] for code in sorted(proofs))
        archive.write_bytes(gzip.compress(bundle, mtime=0))
    if args.check or args.replay:
        expected = json.loads(receipt.read_bytes())
        if args.code is not None:
            expected = {str(args.code): expected[str(args.code)]}
        if results != expected:
            raise ValueError('stored CNF receipt differs')


if __name__ == '__main__':
    main()
