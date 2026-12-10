"""Certify labelled catalogues and replay the cross-edge search for M=17 through 21."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

import networkx as nx

from m22_catalogue import check_orbits, mu
from sat_codegree_seeds import seeds


def catalogue(maximum=21):
    exterior = [g for g in nx.graph_atlas_g() if len(g) == 7]
    exterior_mass = check_orbits(exterior, 7)
    exterior_ranks = [(nx.to_graph6_bytes(g, header=False).decode().strip(), mu(g))
                      for g in exterior]
    dense = {}
    for code in seeds():
        j = nx.from_graph6_bytes(code.encode())
        if j.number_of_edges() == maximum:
            dense[code] = j
    seed_mass = check_orbits(dense.values(), 8, missing_edges=28-maximum)
    ceiling = range(maximum-8, maximum)
    jobs = []
    rows = {}
    for code,j in dense.items():
        cone = j.copy()
        cone.add_edges_from((8,v) for v in j)
        lower = sorted(nx.triangles(cone, v) for v in j)
        if min(dict(j.degree()).values()) == 0 or any(x>y for x,y in zip(lower,ceiling)):
            continue
        rank = mu(cone)
        cases = [(code,w) for w,s in exterior_ranks if rank+s < 9]
        jobs.extend(cases)
        rows[code] = dict(cone_rank=rank, outside_cases=len(cases), triangle_budget=sum(ceiling)-sum(lower))
    expected = {17: 786, 18: 485, 19: 249, 20: 109, 21: 40}[maximum]
    if len(rows) != expected:
        raise ValueError(f"expected {expected} eligible neighbourhoods, found {len(rows)}")
    summary = dict(exterior_classes=len(exterior), labelled_exteriors=exterior_mass,
                   neighbourhood_classes=len(dense), labelled_neighbourhoods=seed_mass,
                   eligible_seeds=len(rows), all_pairs=len(rows)*len(exterior),
                   initially_witnessed_pairs=len(rows)*len(exterior)-len(jobs),
                   checked_pairs=len(jobs), cone_ranks=dict(sorted(Counter(
                       str(row["cone_rank"]) for row in rows.values()).items())))
    return summary, rows, jobs


def replay(checker, threads, jobs, rows, tight=False):
    def batch(chunk):
        command = [checker.resolve()]
        if tight:
            command.append("--tight")
        process = subprocess.run(command, input="".join(f"{j} {w}\n" for j,w in chunk),
                                 stdout=subprocess.PIPE, text=True, check=True)
        lines = process.stdout.splitlines()
        if len(lines) != len(chunk):
            raise ValueError("incomplete output")
        parsed = []
        for (j,w),line in zip(chunk,lines):
            a,b,status,nodes = line.split()
            if (a,b)!=(j,w) or status not in ("1","2") or int(nodes)<1:
                raise ValueError(f"unexpected case result {line}")
            parsed.append((j,w,int(status),int(nodes)))
        return parsed

    for row in rows.values():
        row.update(root_exclusions=0, visited_prefixes=0, surviving_exteriors=[])
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for group in pool.map(batch, [jobs[i::threads] for i in range(threads)]):
            for j,w,status,nodes in group:
                rows[j]["root_exclusions"] += int(status==1 and nodes==1)
                rows[j]["visited_prefixes"] += nodes
                if status==2:
                    rows[j]["surviving_exteriors"].append(w)
    for row in rows.values():
        row["surviving_exteriors"].sort()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="replay all pairs with the compiled audit checker")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--maximum", type=int, choices=range(17,22), default=21)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.jobs<1 or (args.save or args.check) and args.checker is None:
        parser.error("a positive worker count and a checker for receipt operations are required")
    summary,rows,jobs = catalogue(args.maximum)
    print(summary, flush=True)
    if args.checker:
        replay(args.checker, args.jobs, jobs, rows, tight=args.maximum <= 20)
        summary["root_exclusions"] = sum(row["root_exclusions"] for row in rows.values())
        summary["visited_prefixes"] = sum(row["visited_prefixes"] for row in rows.values())
        summary["surviving_pairs"] = sum(len(row["surviving_exteriors"]) for row in rows.values())
        result = dict(summary=summary, by_seed=rows)
        path = Path(__file__).with_name(f"m{args.maximum}_replay.json")
        if args.save:
            path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
        if args.check and result!=json.loads(path.read_text()):
            raise ValueError("saved receipt differs")
        print(summary)
