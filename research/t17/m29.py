"""Check the degree-ten and degree-eleven cones at M=29, and three sharp examples."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import networkx as nx

from m21_example import enumerate_deletions
from m30 import digest
from q10_dense import decode, graphs, labelled_mass
from q10_dense_contacts import labelled_mass as inclusion_exclusion
from q11_census import Retained, edge_count, read_complement, screen
from q11_cover import make_input, run_engine
from q11_examples import ROWS
from q12_cone import canonical_code


EXAMPLES = {
    # Degree at the original maximum, seed M, removed edges, new maximizer, nine-set count.
    10: (33, [(9, 15), (14, 16)], 13, 500),
    11: (31, [(8, 13), (10, 12)], 15, 494),
    12: (31, [(9, 15)], 16, 492),
}


def sharp_examples():
    result = {}
    for degree, (seed, removed, vertex, number) in EXAMPLES.items():
        g = nx.Graph()
        g.add_nodes_from(range(17))
        g.add_edges_from((u, v) for u, v in combinations(g, 2) if ROWS[seed][u] >> v & 1)
        for u, v in removed:
            g.remove_edge(u, v)
        rows = [sum(1 << j for j in g[i]) for i in range(17)]
        counts = [nx.triangles(g, i) for i in range(17)]
        if not (nx.is_connected(g) and len(set(counts)) == 17 and
                max(counts) == counts[vertex] == 29 and g.degree(vertex) == degree):
            raise ValueError(("incorrect example", degree))
        profile = enumerate_deletions(g)
        if profile["maximum"] != 9 or profile["removable_by_size"][9] != number:
            raise ValueError(("wrong deletion profile", degree))
        triangle_degree = sum(bool(rows[j] & rows[vertex]) for j in g[vertex])
        result[str(degree)] = dict(seed=seed, removed=list(map(list, removed)), rows=rows,
                                   triangles=counts, maximizer=vertex,
                                   degree_on_triangle_edges=triangle_degree, **profile)
    return result


def check_cones(codes, order, audit):
    eight, seven, nine = (Retained(order + 1 - k, order) for k in (8, 7, 9))
    stats = Counter()
    for code in codes:
        f = decode(code, order)
        if sum(r.bit_count() for r in f) != order * (order - 1) - 58:
            raise ValueError(("wrong complement size", code))
        if min(r.bit_count() for r in f) < order - 8:
            raise ValueError(("low complement degree", code))
        base = [((1 << order) - 1) ^ r ^ (1 << i) for i, r in enumerate(f)]
        if any((r & s).bit_count() >= 7 for r, s in combinations(base, 2)):
            reason = "eight_common"
        elif nine.supported(f):
            reason = "nine_in_cone"
        else:
            reason = screen(f, eight, seven)
        if reason in {"no_three", "no_four", "residual"}:
            raise ValueError(("unresolved cone", order, code, reason))
        stats[reason] += 1
    print(f"q={order}: {len(codes)} complements, {dict(stats)}", flush=True)
    if audit is not None:
        stream = "".join(f"{c}\n" for c in sorted(codes))
        subprocess.run([audit.resolve(), str(order)], input=stream, text=True, check=True)
    return dict(inputs=len(codes), sha256=digest(codes), exclusions=dict(sorted(stats.items())))


def ten(audit):
    codes = graphs(10, 6)
    mass = sum(factorial(10) // aut for aut in codes.values())
    if mass != labelled_mass(16) or mass != inclusion_exclusion(16):
        raise ValueError("order-ten orbit mass mismatch")
    return dict(labelled=mass, **check_cones(codes, 10, audit))


def compare_nauty(path, expected):
    codes = set()
    discarded = Counter()
    with path.open("rb") as stream:
        for line in stream:
            f = read_complement(line.rstrip(b"\r\n"))
            if sum(r.bit_count() for r in f) != 52:
                raise ValueError("expected 26 complement edges")
            j = [2047 ^ row ^ (1 << i) for i, row in enumerate(f)]
            if 0 in j:
                discarded["isolated"] += 1
                continue
            labels = sorted(row.bit_count() + edge_count(j, row) for row in j)
            if any(c > 18 + i for i, c in enumerate(labels)):
                discarded["invalid_labels"] += 1
                continue
            key = canonical_code(f)
            if key in codes:
                raise ValueError(("repeated geng class", key))
            codes.add(key)
    if discarded != Counter(isolated=71863, invalid_labels=26) or codes != set(expected):
        raise ValueError(("unmatched nauty classes", discarded, len(codes ^ set(expected))))
    print(f"geng: {dict(discarded)}, all {len(codes)} remaining classes agree", flush=True)


def eleven(engine, geng_stream, audit):
    with TemporaryDirectory() as tmp:
        sides = Path(tmp) / "sides.txt"
        make_input(sides)
        result = run_engine(engine.resolve(), 29, sides, Path(tmp) / "codes.txt")
    codes = result.pop("complement_codes")
    if geng_stream is not None:
        compare_nauty(geng_stream, codes)
    return dict(**result, **check_cones(codes, 11, audit))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine", type=Path, help="compiled q11_cover.cpp")
    parser.add_argument("--geng-stream", type=Path, help="graph6 stream from q11_census.h")
    parser.add_argument("--audit-engine", type=Path, help="compiled m29_audit.cpp")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = {"10": ten(args.audit_engine),
            "11": eleven(args.engine, args.geng_stream, args.audit_engine),
            "sharp_examples": sharp_examples()}
    path = Path(__file__).with_suffix(".json")
    if args.save:
        path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check and data != json.loads(path.read_bytes()):
        raise ValueError("M=29 receipt differs")
