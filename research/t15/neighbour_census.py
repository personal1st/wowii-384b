"""Validate the complete cone list and compare small orders with the older Python atlas."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph_small"))
from extend import neighbourhoods


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=HERE / "cones.g6.gz")
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = args.file.read_bytes()
    if args.file.suffix == ".gz":
        data = gzip.decompress(data)
    proc = subprocess.run([str(args.checker.resolve()), "--verify"], input=data,
                          stdout=subprocess.PIPE, check=True)
    hist = json.loads(proc.stdout)
    # At most nine vertices in the cone. Removing eight leaves at most one,
    # so all small graphs passing the order/edge/degree bounds are admissible.
    small = Counter((len(g), g.number_of_edges()) for g in neighbourhoods()
                    if 6 <= len(g) <= 8 and g.number_of_edges() >= 14
                    and min(dict(g.degree()).values()) >= 1
                    and max(dict(g.degree()).values()) <= 7)
    if small != {(int(q), int(m)): x for q, counts in hist.items()
                 if int(q) <= 8 for m, x in counts.items()}:
        raise ValueError("small-neighbourhood atlas mismatch")
    result = {"sha256": hashlib.sha256(data).hexdigest(),
              "candidates": sum(sum(counts.values()) for counts in hist.values()),
              "by_order": {q: sum(counts.values()) for q, counts in hist.items()},
              "by_order_then_edge_count": hist,
              "independent_atlas_candidates_through_eight": small.total()}
    body = (json.dumps(result, indent=2) + "\n").encode()
    dest = HERE / "neighbour_census.json"
    if args.check:
        if dest.read_bytes() != body:
            raise SystemExit("saved candidate census differs")
    else:
        dest.write_bytes(body)
    print(result["candidates"], result["sha256"])


if __name__ == "__main__":
    main()
