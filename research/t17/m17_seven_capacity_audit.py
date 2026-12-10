"""Compare every eligible (cone, exterior) capacity verdict with its catalogue."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

import networkx as nx
from sat_m22 import removable_number


def audit(binary, maximum):
    path = Path(__file__).with_name(f"m{maximum}_exterior_capacity.json")
    reference = json.loads(path.read_text())
    exterior = [(nx.to_graph6_bytes(w, header=False).decode().strip(), removable_number(w))
                for w in nx.graph_atlas_g() if len(w) == 7]
    pairs = []
    expected = set()
    for code, originally_excluded in reference["excluded"].items():
        cone = nx.from_graph6_bytes(code.encode())
        assert cone.number_of_edges() == maximum
        cone.add_edges_from((8, i) for i in range(8))
        ceiling = 8-removable_number(cone)
        pairs.extend((code, w) for w, rank in exterior if rank <= ceiling)
        expected.update((code, w) for w in originally_excluded)
    assert len(pairs) == reference["pairs"]
    output = subprocess.run([binary], input="".join(f"{j} {w}\n" for j, w in pairs),
                            text=True, capture_output=True, check=True)
    rows = [line.split() for line in output.stdout.splitlines()]
    assert [(r[0], r[1]) for r in rows] == pairs
    actual = {(r[0], r[1]) for r in rows if int(r[2])}
    if actual != expected:
        raise ValueError(f"capacity verdict mismatch {sorted(actual ^ expected)[:4]}")
    matchings = Counter()
    for r in rows:
        if len(r) == 7:
            four, four_cap, five, five_cap = map(int, r[3:])
            stage = "four" if four > four_cap else "five" if five > five_cap else "residual"
            matchings[stage] += 1
    return dict(pairs=len(pairs), capacity_exclusions=len(actual),
                differing_pairs=0, matching_comparisons=dict(matchings))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    results = {str(m):audit(args.checker.resolve(), m) for m in (17, 18)}
    path = Path(__file__).with_suffix(".json")
    if args.check and results != json.loads(path.read_text()):
        raise ValueError("capacity audit receipt differs")
    if args.save:
        path.write_text(json.dumps(results, indent=2)+"\n")
    print(results)
