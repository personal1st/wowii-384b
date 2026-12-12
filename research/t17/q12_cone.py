"""Build and compare two exhaustive catalogues for a twelve-degree maximum at t=17."""
import argparse
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path
import subprocess
import tempfile

import networkx as nx

from q10_dense import canonical, decode


def make_sides(path):
    atlas = nx.graph_atlas_g()
    all_rows = {}
    for n in (4, 5, 6, 7):
        found = {}
        for graph in atlas:
            if len(graph) != n:
                continue
            order = sorted(graph, key=lambda x: (graph.degree(x), x))
            rows = tuple(sum(1 << j for j, y in enumerate(order) if y in graph[x])
                         for x in order)
            key, automorphisms = canonical(rows)
            if key in found:
                raise ValueError(("duplicate side", n, key))
            found[key] = rows, factorial(n) // automorphisms
        if sum(weight for _, weight in found.values()) != 1 << comb(n, 2):
            raise ValueError(("incomplete side atlas", n))
        all_rows[n] = [rows for rows, _ in found.values()]
    with path.open("w", encoding="ascii") as out:
        for d in (4, 5):
            for a in all_rows[d]:
                if all(x & y for x, y in combinations(a, 2)):
                    for b in all_rows[11-d]:
                        print(d, *a, *b, file=out)


def canonical_code(rows):
    """Use q10_dense's convention, skipping swaps of adjacent or nonadjacent twins."""
    degree_classes = {}
    for i, row in enumerate(rows):
        degree_classes.setdefault(row.bit_count(), []).append(i)

    def visit(cells):
        while True:
            masks = [sum(1 << u for u in cell) for cell in cells]
            refined = []
            for cell in cells:
                groups = {}
                for u in cell:
                    profile = tuple((rows[u] & mask).bit_count() for mask in masks)
                    groups.setdefault(profile, []).append(u)
                refined.extend(groups[p] for p in sorted(groups))
            if len(cells) == len(refined):
                break
            cells = refined
        for i, cell in enumerate(cells):
            if len(cell) == 1:
                continue
            reps = []
            for u in cell:
                if all((rows[u] ^ rows[v]) & ~((1 << u) | (1 << v)) for v in reps):
                    reps.append(u)
            return min(visit(cells[:i] + [[u], [v for v in cell if v != u]] + cells[i+1:])
                       for u in reps)
        order = [cell[0] for cell in cells]
        code = 0
        for i, u in enumerate(order):
            for v in order[:i]:
                code = 2*code + ((rows[u] >> v) & 1)
        return code

    return visit([degree_classes[k] for k in sorted(degree_classes)])


def codes_from(path, expected):
    seen = set()
    count = 0
    with path.open(encoding="ascii") as stream:
        for line in stream:
            rows = tuple(map(int, line.split()))
            if len(rows) != 12:
                raise ValueError(("wrong order", rows))
            seen.add(canonical_code(rows))
            count += 1
    if count != expected:
        raise ValueError(("row count", count, expected))
    return seen


def verify(code, m):
    j = decode(code, 12)
    if canonical(j)[0] != code or sum(x.bit_count() for x in j) != 2*m:
        raise ValueError(("encoding", code))
    if any(not 1 <= row.bit_count() <= 7 for row in j):
        raise ValueError(("degree", code))
    cone = [row | 4096 for row in j] + [4095]
    if any((a & b).bit_count() > 7 for a, b in combinations(cone, 2)):
        raise ValueError(("codegree", code))
    for retained in combinations(range(13), 4):
        mask = sum(1 << i for i in retained)
        if all(mask >> i & 1 or (mask & row).bit_count() >= 2 for i, row in enumerate(cone)):
            raise ValueError(("nine deletable in cone", code, retained))
    labels = [sum((j[x] & row).bit_count() for x in range(12) if row >> x & 1)//2
              + row.bit_count() for row in j]
    if any(label > m-12+i for i, label in enumerate(sorted(labels))):
        raise ValueError(("base labels", code))


def generate(generator, audit, directory, maximum=None):
    sides = directory / "sides.txt"
    make_sides(sides)
    cases_to_test = range(31, 36) if maximum is None else [maximum]
    command = [audit, directory / "audit"]
    if maximum is not None:
        command.append(str(maximum))
    result = subprocess.run(command, check=True, capture_output=True, text=True)
    audit_counts = {}
    for line in result.stdout.splitlines():
        degree, m, tested, survivors = map(int, line.split())
        audit_counts[degree, m] = {"tested": tested, "survivors": survivors}
    if set(audit_counts) != {(d, m) for d in (4, 5) for m in cases_to_test}:
        raise ValueError("missing audit branch")
    cases = {}
    for m in cases_to_test:
        rows = directory / f"rows-{m}.txt"
        result = subprocess.run([generator, str(m), sides, rows],
                                check=True, capture_output=True, text=True)
        complete, triples, fours, ranks = map(int, result.stdout.split())
        codes = codes_from(rows, ranks)
        alternate = set()
        for d in (4, 5):
            path = directory / f"audit-{d}-{m}.txt"
            alternate |= codes_from(path, audit_counts[d, m]["survivors"])
        if alternate != codes:
            raise ValueError(("catalogues differ", m, sorted(alternate ^ codes)))
        for code in sorted(codes):
            verify(code, m)
        cases[str(m)] = {
            "rooted_complete": complete,
            "after_triples": triples,
            "after_fours": fours,
            "after_label_bound": ranks,
            "attachment_first": {str(d): audit_counts[d, m] for d in (4, 5)},
            "base_codes": sorted(codes),
        }
        print(f"M={m}: {len(codes)} common base classes", flush=True)
    return {"cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generator", type=Path, help="compiled q12_cone.cpp")
    parser.add_argument("audit", type=Path, help="compiled q12_cone_audit.cpp")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        data = generate(args.generator.resolve(), args.audit.resolve(), Path(directory))
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check and data != json.loads(receipt.read_bytes()):
        raise ValueError("stored catalogue differs")
