"""Generate and certify the rooted complement catalogue for q=11, M=31..35."""
import argparse
from itertools import combinations
from hashlib import sha256
import json
from math import comb, factorial
from pathlib import Path
import subprocess
import tempfile

import networkx as nx

from q10_dense import canonical, decode
from q11_census import read_complement


def make_input(path):
    graphs = nx.graph_atlas_g()
    by_order = {}
    for n in (3, 4, 6, 7):
        representatives = []
        masses = {}
        for g in graphs:
            if len(g) != n:
                continue
            order = sorted(g, key=lambda i: (g.degree(i), i))
            rows = [sum(1 << j for j, w in enumerate(order) if w in g[v]) for v in order]
            key, aut = canonical(rows)
            if key in masses:
                raise ValueError(("duplicate side graph", n, key))
            masses[key] = factorial(n) // aut
            representatives.append(rows)
        if sum(masses.values()) != 1 << comb(n, 2):
            raise ValueError(("missing side graphs", n))
        by_order[n] = representatives
    with path.open("w", encoding="ascii") as out:
        for d in (3, 4):
            for a in by_order[d]:
                if all(a):  # A has no isolate.
                    for b in by_order[10-d]:
                        print(d, *a, *b, file=out)


def run_engine(engine, maximum, sides, output, all_twins=False):
    args = [engine, str(maximum), sides, output]
    if all_twins:
        args.append("--all-twins")
    result = subprocess.run(args, check=True, capture_output=True, text=True)
    complete, pairs, triples, labels, distinct = map(int, result.stdout.split())
    codes = [int(line) for line in output.read_text(encoding="ascii").splitlines()]
    if codes != sorted(set(codes)) or len(codes) != distinct:
        raise ValueError(("bad output", maximum))
    return {"rooted_complete": complete, "after_pair_tests": pairs,
            "after_triple_test": triples, "after_label_test": labels,
            "complement_codes": codes}


def verify_survivors(codes, maximum):
    """Reconstruct the cone and check every retained triple literally."""
    triples = [sum(1 << i for i in t) for t in combinations(range(12), 3)]
    seen = set()
    for code in codes:
        f = decode(code, 11)
        key, _ = canonical(f)
        if key != code or key in seen:
            raise ValueError(("noncanonical or repeated", code))
        seen.add(key)
        if sum(row.bit_count() for row in f) != 2 * (55-maximum):
            raise ValueError(("wrong size", code))
        if any(not 3 <= row.bit_count() <= 9 for row in f):
            raise ValueError(("wrong degree", code))
        cone = [4095 ^ (1 << i) ^ row for i, row in enumerate(f)] + [2047]
        if any((x & y).bit_count() >= 8 for x, y in combinations(cone, 2)):
            raise ValueError(("eight common neighbours", code))
        if any(all(k >> v & 1 or (k & row).bit_count() >= 2 for v, row in enumerate(cone))
               for k in triples):
            raise ValueError(("the cone deletes nine", code))
        base = [sum(bool(cone[x] & (1 << y)) for x, y in combinations(range(12), 2)
                    if row >> x & 1 and row >> y & 1) for row in cone[:11]]
        if any(t > maximum-11+i for i, t in enumerate(sorted(base))):
            raise ValueError(("impossible base counts", code))


def compare_geng(cases, path):
    """Match actual output streams and the exceptional four-exterior cases up to isomorphism."""
    directory = Path(__file__).parent
    census = json.loads((directory / "q11_census.json").read_bytes())
    exterior = json.loads((directory / "q11_exterior.json").read_bytes())["cases"]
    raw = {s: set() for s in cases}
    seen = {s: set() for s in cases}
    for line in path.read_bytes().splitlines():
        f = read_complement(line)
        m = str(55 - sum(row.bit_count() for row in f)//2)
        if line in raw[m]:
            raise ValueError(("duplicate geng output", m, line))
        raw[m].add(line)
        if any(row.bit_count() == 10 for row in f):
            continue  # In J there would be an isolated vertex.
        key, _ = canonical(f)
        if key in seen[m]:
            raise ValueError(("repeated isomorphism class", m, key))
        seen[m].add(key)
    for m, record in cases.items():
        digest = sha256(b"".join(line+b"\n" for line in sorted(raw[m]))).hexdigest()
        if digest != census[m]["residual_graph6_sha256"]:
            raise ValueError(("geng stream differs from its certified receipt", m))
        if seen[m] != set(record["complement_codes"]):
            raise ValueError(("neighbourhood catalogues differ", m))
        exceptions = [code.encode("ascii") for code in census[m]["five_retained_codes"]]
        if any(code not in raw[m] for code in exceptions):
            raise ValueError(("unrecognised exceptional graph", m))
        keys = sorted(canonical(read_complement(code))[0] for code in exceptions)
        if keys != exterior[m]["five_kept_codes"]:
            raise ValueError(("five-kept exception lists differ", m))
        print(f"M={m}: both lists match ({len(seen[m])} neighbourhoods, {len(keys)} five-kept cases)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine", type=Path, help="compiled q11_cover.cpp")
    parser.add_argument("--all-twins", action="store_true",
                        help="repeat with unordered contacts of twin vertices")
    parser.add_argument("--compare-g6", type=Path, help="compare with the raw geng plugin output")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    cases = {}
    with tempfile.TemporaryDirectory() as directory:
        sides = Path(directory) / "sides.txt"
        output = Path(directory) / "survivors.txt"
        make_input(sides)
        for maximum in range(35, 30, -1):
            case = run_engine(args.engine.resolve(), maximum, sides, output)
            codes = case["complement_codes"]
            verify_survivors(codes, maximum)
            if args.all_twins:
                repeated = run_engine(args.engine.resolve(), maximum, sides, output, all_twins=True)
                if repeated["complement_codes"] != codes:
                    raise ValueError(("twin ordering mismatch", maximum))
            cases[str(maximum)] = case
            print(f"M={maximum}: {len(codes)} surviving complement classes", flush=True)
    data = dict(cases=cases)
    if args.compare_g6:
        compare_geng(cases, args.compare_g6)
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and data != json.loads(receipt.read_bytes()):
        raise ValueError("stored complement catalogue differs")


if __name__ == "__main__":
    main()
