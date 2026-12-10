"""Replay the seven-point extension search on the frozen graph6 catalogue."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--check", action="store_true", help="compare all counters with the receipt")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    census = json.loads((HERE / "neighbour_census.json").read_bytes())
    data = (HERE / "cones.g6").read_bytes()
    if hashlib.sha256(data).hexdigest() != census["sha256"]:
        raise SystemExit("input catalogue SHA-256 mismatch")
    orders = range(6, 13)
    groups = {q: [] for q in orders}
    for line in data.splitlines(keepends=True):
        groups[line[0] - 63].append(line)
    for q in orders:
        if len(groups[q]) != sum(census["by_order_then_edge_count"][str(q)].values()):
            raise SystemExit(f"input count mismatch at order {q}")

    with TemporaryDirectory() as tmp:
        def compute(q):
            file = Path(tmp) / f"neighbours-{q}.g6"
            file.write_bytes(b"".join(groups[q]))
            run = subprocess.run([str(args.checker.resolve()), "13", str(file)],
                                 check=True, stdout=subprocess.PIPE)
            result = json.loads(run.stdout)
            row, = result["by_order"]
            if result["target"] != 13 or result["unresolved"] or row["q"] != q or row["cones"] != len(groups[q]):
                raise SystemExit(f"incomplete result at order {q}")
            print(f"q={q}  {row['cones']:,} neighbourhoods  {row['seeds']:,} seeds", flush=True)
            return row

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(compute, orders))
    result = {"target": 13, "by_order": rows, "unresolved": 0}
    if args.check:
        if result != json.loads((HERE / "extensions.json").read_bytes()):
            raise SystemExit("extension search differs from receipt")
        print("All seven orders match the saved receipt.")
    else:
        print(json.dumps(result))


if __name__ == "__main__":
    main()
