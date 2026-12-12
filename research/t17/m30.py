"""Generate the degree-ten and degree-eleven neighbourhoods at M=30, then test exteriors."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import networkx as nx

from m21_example import enumerate_deletions
from q10_dense import decode, graphs, labelled_mass
from q10_dense_contacts import labelled_mass as inclusion_exclusion
from q11_census import Retained, read_complement, screen
from q11_cover import make_input, run_engine
from q11_examples import ROWS
from q12_cone import canonical_code


def digest(codes):
    return sha256("".join(f"{c}\n" for c in sorted(codes)).encode("ascii")).hexdigest()


def sharp_example():
    graph = nx.Graph()
    graph.add_nodes_from(range(17))
    graph.add_edges_from((u, v) for u, v in combinations(graph, 2) if ROWS[31][u] >> v & 1)
    graph.remove_edge(9, 14)
    counts = [nx.triangles(graph, v) for v in range(17)]
    if not (nx.is_connected(graph) and len(set(counts)) == 17 and
            max(counts) == counts[15] == 30 and graph.degree(15) == 11):
        raise ValueError("wrong M=30 example")
    result = enumerate_deletions(graph)
    if result["maximum"] != 9 or result["removable_by_size"][9] != 491:
        raise ValueError("wrong deletion profile")
    return dict(triangles=counts, **result)


def check_catalogue(codes, order):
    eight = Retained(order-7, order)
    seven = Retained(order-6, order)
    nine = Retained(order-8, order)
    counts = Counter()
    eligible = set()
    for code in codes:
        f = decode(code, order)
        if min(row.bit_count() for row in f) < order-8:
            raise ValueError(("degree too small", order, code))
        if sum(row.bit_count() for row in f) != order*(order-1)-60:
            raise ValueError(("edge count", order, code))
        base = [((1 << order)-1) ^ row ^ (1 << i) for i, row in enumerate(f)]
        if any((u & v).bit_count() >= 7 for u, v in combinations(base, 2)):
            reason = "eight_common"
        elif nine.supported(f):
            reason = "nine_in_cone"
        else:
            reason = screen(f, eight, seven)
        if reason in {"no_three", "no_four", "residual"}:
            raise ValueError(("exterior not excluded", code, reason))
        if reason in {"four_labels", "five_labels", "four_retained", "five_retained"}:
            eligible.add(code)
        counts[reason] += 1
    print(f"q={order}: {len(codes)} inputs, {dict(counts)}", flush=True)
    return dict(inputs=len(codes), sha256=digest(codes), exclusions=dict(sorted(counts.items()))), eligible


def audit_exteriors(engine, codes, order):
    if engine:
        stream = "".join(f"{code}\n" for code in sorted(codes))
        subprocess.run([engine.resolve(), str(order)], text=True, input=stream, check=True)


def ten(audit):
    codes = graphs(10, 5)
    mass = sum(factorial(10)//aut for aut in codes.values())
    if mass != labelled_mass(15) or mass != inclusion_exclusion(15):
        raise ValueError("order-ten orbit mass mismatch")
    result, _ = check_catalogue(codes, 10)
    result["labelled"] = mass
    audit_exteriors(audit, codes, 10)
    return result


def compare_stream(path, expected):
    # The geng plugin omits the isolated-base and sorted-label tests.
    codes = set()
    counts = Counter()
    with path.open("rb") as stream:
        for line in stream:
            f = read_complement(line.rstrip(b"\r\n"))
            if sum(r.bit_count() for r in f) != 50:
                raise ValueError("expected exactly 25 complement edges")
            j = [2047 ^ row ^ (1 << i) for i, row in enumerate(f)]
            if 0 in j:
                counts["isolated"] += 1
                continue
            labels = sorted(row.bit_count() + sum(bool(j[x] & (1 << y))
                            for x, y in combinations(range(11), 2)
                            if row >> x & 1 and row >> y & 1) for row in j)
            if any(label > 19+i for i, label in enumerate(labels)):
                counts["labels"] += 1
                continue
            key = canonical_code(f)
            if key in codes:
                raise ValueError(("repeated geng class", key))
            codes.add(key)
    if codes != expected:
        raise ValueError(("catalogues differ", len(codes ^ expected)))
    print(f"geng: {dict(counts)}, all {len(codes)} remaining classes agree", flush=True)


def eleven(engine, geng_stream, audit):
    with TemporaryDirectory() as tmp:
        sides = Path(tmp) / "sides.txt"
        make_input(sides)
        result = run_engine(engine, 30, sides, Path(tmp) / "codes.txt")
    codes = result.pop("complement_codes")
    stats, eligible = check_catalogue(codes, 11)
    if len(eligible) != len(codes):
        raise ValueError("unexpected output from rooted generator")
    if geng_stream:
        compare_stream(geng_stream, eligible)
    audit_exteriors(audit, codes, 11)
    return dict(**result, **stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine", type=Path, help="compiled q11_cover.cpp")
    parser.add_argument("--geng-stream", type=Path, help="optional graph6 stream from q11_census.h")
    parser.add_argument("--audit-engine", type=Path, help="optional compiled m30_audit.cpp")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = {"10": ten(args.audit_engine),
            "11": eleven(args.engine.resolve(), args.geng_stream, args.audit_engine),
            "sharp_example": sharp_example()}
    path = Path(__file__).with_suffix(".json")
    if args.save:
        path.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and data != json.loads(path.read_bytes()):
        raise ValueError("M=30 receipt differs")
