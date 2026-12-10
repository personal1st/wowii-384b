"""Stream canonical high-core classes through the decoration verifier (Linux/WSL).

Example: python3 research/t13/core_run.py 12 --shards 128 --jobs 4
The JSON includes every residue, exact successful exit checks, and input hashes.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / ".lake" / "t13"


def run_shard(h, residue, total):
    cmd = [str(CACHE / "core_geng"), "-c", str(h)]
    if total > 1:
        cmd.append(f"{residue}/{total}")
    generator = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        checker = subprocess.Popen([str(CACHE / "core_check"), str(h)],
                                   stdin=generator.stdout, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        generator.stdout.close()
        raw, errors = checker.communicate()
        log = generator.stderr.read().decode()
        if generator.wait() or checker.returncode:
            raise RuntimeError((residue, log, errors.decode()))
    finally:
        if generator.poll() is None:
            generator.kill()
            generator.wait()
    row = json.loads(raw)
    if f">Z {row['input_cores']} graphs generated " not in log:
        raise ValueError((residue, row, log))
    if row["passing_witnesses"] != row["decorations_with_target_t_and_valid_degrees"]:
        raise ValueError((residue, row))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, choices=range(7, 13))
    parser.add_argument("--shards", type=int, required=True)
    parser.add_argument("--jobs", type=int, required=True)
    parser.add_argument("--check", action="store_true", help="compare with the saved result")
    args = parser.parse_args()
    if min(args.shards, args.jobs) < 1:
        parser.error("positive shard and worker counts required")
    rows = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs = {pool.submit(run_shard, args.h, i, args.shards): i for i in range(args.shards)}
        for job in as_completed(jobs):
            i = jobs[job]
            rows[i] = job.result()
            print(f"order {args.h}: completed {len(rows)}/{args.shards} "
                  f"(residue {i})", file=sys.stderr, flush=True)
    result = {"h": args.h, "target_t": 2*((args.h+1)//2)+1, "shards": args.shards}
    result["total"] = {key: sum(r[key] for r in rows.values()) for key in rows[0]
                       if key not in ("h", "target_t")}
    result["by_residue"] = [rows[i] for i in range(args.shards)]
    result["sha256"] = {}
    for name in ("research/t13/core_plugin.h", "research/t11/check.cpp",
                 ".lake/t11/nauty2_9_3.tar.gz"):
        result["sha256"][name] = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
    path = ROOT / "research" / "t13" / f"core_{args.h}.json"
    encoded = json.dumps(result, indent=2) + "\n"
    if args.check:
        if encoded.encode() != path.read_bytes():
            raise SystemExit(f"{path}: receipt differs")
    else:
        path.write_bytes(encoded.encode())
    print(json.dumps(result["total"]))


if __name__ == "__main__":
    main()
