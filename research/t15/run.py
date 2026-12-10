"""Run disjoint graph6 shards. Completed shards can be reused with the same binary and data."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[1] / ".lake/t15"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker", type=Path, required=True)
    p.add_argument("--inputs", type=Path, default=CACHE)
    p.add_argument("--orders", type=int, nargs="+", default=list(range(6, 15)))
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--shards", type=int, default=32)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    checker = args.checker.resolve()
    if min(args.jobs,args.shards)<1:
        p.error("positive shard and job counts required")
    folder = CACHE / ("shards-" + sha256(checker.read_bytes()).hexdigest()[:16])
    folder.mkdir(parents=True, exist_ok=True)
    parts, groups, digests = [], {}, {}
    for q in args.orders:
        data = (args.inputs / f"neighbours-{q}.g6").read_bytes()
        lines = data.splitlines(keepends=True)
        if not lines or any(line[0] != 63+q for line in lines):
            raise ValueError(f"missing or mixed-order catalogue at {q}")
        digests[q] = sha256(data).hexdigest()
        count = min(args.shards, len(lines))
        groups[q] = [None] * count
        for i in range(count):
            block = b"".join(lines[i::count])
            base = folder / f"{q}-{i}-{sha256(block).hexdigest()[:20]}"
            parts.append((q, i, base, block, len(lines[i::count])))

    def run(part):
        q, i, base, block, length = part
        receipt = base.with_suffix(".json")
        if receipt.exists():
            result = json.loads(receipt.read_bytes())
        else:
            graphfile = base.with_suffix(".g6")
            graphfile.write_bytes(block)
            checked = subprocess.run([str(checker), str(graphfile)], check=True, stdout=subprocess.PIPE)
            result = json.loads(checked.stdout)
            if result["counterexamples"] or result["inputs"] != length:
                raise RuntimeError((q, i, result))
            temp = receipt.with_suffix(".tmp")
            temp.write_bytes(checked.stdout)
            temp.replace(receipt)
        if result["inputs"]!=length or result["counterexamples"]:
            raise RuntimeError((q,i,result))
        return q, i, result

    completed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = [pool.submit(run, part) for part in parts]
        for job in as_completed(jobs):
            q, i, item = job.result()
            groups[q][i] = item
            completed += 1
            if completed % 16 == 0 or completed==len(parts):
                print(f"{completed}/{len(parts)} complete", flush=True)
    for q, rows in sorted(groups.items()):
        total = {key:sum(row[key] for row in rows) for key in rows[0]}
        result = {"q": q, "graph6_sha256": digests[q], "totals": total}
        path = HERE / f"order{q}.json"
        if args.check:
            if json.loads(path.read_bytes())!=result:
                raise ValueError(f"saved result differs at order {q}")
        else:
            path.write_bytes((json.dumps(result,indent=2)+"\n").encode())
        print(q,total,flush=True)


if __name__=="__main__":
    main()
