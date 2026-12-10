"""Independent extension audit on all six-vertex kernels and selected larger ones.

Use direct constraints on every removable subset, represent edges by ordinary
attachment tuples, and determine diversity feasibility via bipartite matching.
"""
import argparse
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement, product
import json
import operator
from pathlib import Path
import sys

import networkx as nx


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "t11"))
from independent_cones import append_one, cone, extend, graph, removable, rows, triangle_counts


def select(inputs):
    seeds = []
    for q in (6, 7, 8):
        types = set()
        for code in (inputs / f"neighbours-{q}.g6").read_bytes().splitlines():
            if q > 6:
                a = cone(rows(nx.from_graph6_bytes(code)))
                if next(removable(a, 6), None) is not None:
                    family = "six"
                else:
                    intersection = reduce(operator.and_, removable(a, 5))
                    family = ("five", intersection.bit_count())
                if family in types:
                    continue
                types.add(family)
            seeds.append(code)
    return seeds


def run(code):
    g = nx.from_graph6_bytes(code)
    base = cone(rows(g))
    center = len(g)
    maximum = g.number_of_edges()
    statistics = Counter(cones=1)

    def feasible(t):
        return t[center] == maximum and max(t) <= maximum

    def masks(size, family):
        return [p for p in range(1 << size) if all((p & ~s).bit_count() <= 1 for s in family)]

    def finish(a, family):
        statistics["seeds"] += 1
        allowed = masks(len(a), family)
        pinned = reduce(operator.and_, family)
        sub = [p for p in allowed if p & ~pinned == 0]
        ts = triangle_counts(a)
        assert ts == tuple(nx.triangles(graph(a)).values())
        pieces = [(p,) for p in allowed if p.bit_count() >= 2]
        pieces.extend(combinations_with_replacement(sub, 2))
        retained = []
        deltas = [0] * len(a)
        outside = {0}
        for piece in pieces:
            b = extend(a, piece)
            bt = triangle_counts(b)
            new = bt[len(a):]
            if not any(new) or not feasible(bt) or next(removable(b, 7), None) is not None:
                continue
            retained.append(piece)
            outside.update(new)
            deltas = [max(d, count - old) for d, count, old in zip(deltas, bt, ts)]
        # Assign hypothetical distinct values to different internal vertices. Each
        # outside value is given freely, so it cannot be counted a second time.
        match = {}
        def assign(i, tried):
            for value in range(ts[i], min(maximum, ts[i] + 6*deltas[i]) + 1):
                if value in outside or value in tried:
                    continue
                tried.add(value)
                if value not in match or assign(match[value], tried):
                    match[value] = i
                    return True
            return False
        for i in range(len(a)):
            assign(i, set())
        if len(outside) + len(match) < 13:
            statistics["matching_prunes"] += 1
            return
        def visit(b, start, used):
            statistics["visited"] += 1
            bt = triangle_counts(b)
            diversity = len(set(bt) | {0})
            if diversity >= 13:
                raise ValueError((code, b, bt))
            statistics["max_at_visited"] = max(statistics["max_at_visited"], diversity)
            if used < 6:
                for index in range(start, len(retained)):
                    child = extend(b, retained[index])
                    if feasible(triangle_counts(child)) and next(removable(child, 7), None) is None:
                        visit(child, index, used + 1)
        visit(a, 0, 0)

    six = list(removable(base, 6))
    if six:
        finish(base, six)
        return statistics
    statistics["missing"] += 1
    family = list(removable(base, 5))
    assert family
    permitted = masks(len(base), family)
    common = reduce(operator.and_, family)
    pinned = [p for p in permitted if p & ~common == 0]

    def promote(b, label):
        if not feasible(triangle_counts(b)) or next(removable(b, 7), None) is not None:
            return
        good = list(removable(b, 6))
        if not good:
            raise AssertionError((code, b))
        statistics[label] += 1
        finish(b, good)
    for p in set(range(1 << len(base))) - set(permitted):
        promote(append_one(base, p), "one")
    for x, y in combinations_with_replacement(permitted, 2):
        if (x | y) & ~common:
            promote(extend(base, (x, y)), "edge")
    for x, (y, z), yz in product(pinned, combinations_with_replacement(pinned, 2), (False, True)):
        # x is the middle of the path. y and z can also be adjacent.
        b = extend(base, (x, y))
        promote(append_one(b, z | (1 << len(base)) | (int(yz) << (len(base)+1))), "triple")
    finish(base, family)
    return statistics


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, default=HERE.parents[1] / ".lake/t13")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--write-input", type=Path, help="write the selected graph6 records and exit")
    parser.add_argument("--compare-cpp-json", type=Path, help="compare per-order seed and promotion counts")
    args = parser.parse_args()
    sample = select(args.inputs)
    if args.write_input:
        args.write_input.write_bytes(b"\n".join(sample) + b"\n")
        return
    by_order = {}
    for code in sample:
        s = run(code)
        q = code[0] - 63
        item = by_order.setdefault(q, Counter())
        peak = max(item["max_at_visited"], s["max_at_visited"])
        item.update(s)
        item["max_at_visited"] = peak
        print(code.decode(), dict(s), file=sys.stderr, flush=True)
    if args.compare_cpp_json:
        expected = json.loads(args.compare_cpp_json.read_text(encoding="utf-8"))
        if expected["target"] != 13 or expected["unresolved"] != 0:
            raise ValueError("unexpected C++ result")
        groups = {item["q"]: item for item in expected["by_order"]}
        if by_order.keys() != groups.keys():
            raise ValueError("different input orders")
        for q, stats in by_order.items():
            for field in ("cones", "missing", "one", "edge", "triple", "seeds"):
                if stats[field] != groups[q][field]:
                    raise ValueError((q, field, stats[field], groups[q][field]))
    report = {"graph6": [s.decode() for s in sample], "by_order": by_order, "unresolved": 0}
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    dest = HERE / "neighbour_extension_sample.json"
    if args.check:
        if dest.read_bytes() != encoded.encode():
            raise SystemExit("sample extension counts differ")
    else:
        dest.write_bytes(encoded.encode())
    print(encoded, end="")


if __name__ == "__main__":
    main()
