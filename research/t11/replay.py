"""Verify complete core streams and compare the checker's stage counts to the receipt."""
import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path
import subprocess

import networkx as nx


HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[1] / ".lake" / "t11"


def verify_sharp():
    example = json.loads((HERE / "sharp.json").read_text(encoding="utf-8"))
    graph = nx.from_graph6_bytes(example["graph6"].encode("ascii"))
    vertices = set(graph)
    counts = [nx.triangles(graph, v) for v in sorted(vertices)]

    def removable(selected):
        return all(len(set(graph[v]) - selected) >= 2 for v in selected)

    histogram = [sum(removable(set(s)) for s in combinations(vertices, k))
                 for k in range(len(graph) + 1)]
    maximum = max(k for k, count in enumerate(histogram) if count)
    witness = set(example["maximum_removable_set"])
    checks = [
        nx.is_connected(graph),
        len(graph) == example["order"],
        graph.number_of_edges() == example["size"],
        sorted(sorted(e) for e in graph.edges) == example["edges"],
        counts == example["triangles_per_vertex"],
        len(set(counts)) == example["distinct_triangle_counts"] == 11,
        2 ** len(graph) == example["subsets_checked"],
        histogram == example["removable_subset_counts_by_size"],
        maximum == example["maximum_removable_size"] == len(witness) == 6,
        removable(witness),
        vertices - witness == set(example["minimum_2_dominating_set"]),
    ]
    if not all(checks):
        raise SystemExit("sharp.json: graph and certificate disagree")
    print(f"sharp.json: {2 ** len(graph):,} subsets, {histogram[6]} removable six-sets")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, default=CACHE)
    parser.add_argument("--source", choices=["both", "catalogue", "geng"], default="both")
    args = parser.parse_args()
    verify_sharp()
    receipt = json.loads((HERE / "core_census.json").read_text(encoding="utf-8"))
    sources = ["catalogue", "geng"] if args.source == "both" else [args.source]
    for expected in receipt["results"]:
        h = expected["h"]
        for source in sources:
            name = f"graph{h}c.g6" if source == "catalogue" else f"geng{h}.g6"
            path = args.inputs / name
            with path.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
            if digest != receipt["sha256"][name]:
                raise SystemExit(f"{name}: SHA-256 differs from receipt")
            run = subprocess.run([str(args.checker.resolve()), str(h), str(path)],
                                 check=True, stdout=subprocess.PIPE, text=True)
            actual = json.loads(run.stdout)
            if actual != expected:
                raise SystemExit(f"{name}: different search counts: {actual}")
            print(f"{name}: {actual['input_cores']:,} cores, "
                  f"{actual['passing_witnesses']:,} final witnesses, all counts match")


if __name__ == "__main__":
    main()
