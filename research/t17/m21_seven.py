"""Replay the nine-set deficit search for every eight-degree cone of the selected rank."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess

import networkx as nx

from sat_codegree_seeds import seeds
from sat_m22 import removable_number


def run(checker, jobs, maximum=21, checkpoint=None, prior_runs=(), mode_map=None):
    exterior = [
        (nx.to_graph6_bytes(w, header=False).decode("ascii").strip(), removable_number(w))
        for w in nx.graph_atlas_g() if len(w) == 7
    ]
    cones = []
    for code in seeds():
        j = nx.from_graph6_bytes(code.encode("ascii"))
        if j.number_of_edges() != maximum or min(dict(j.degree()).values()) < 1:
            continue
        c = j.copy()
        c.add_edges_from((8, u) for u in range(8))
        labels = sorted(nx.triangles(c, u) for u in range(8))
        if any(value > maximum-8+i for i, value in enumerate(labels)):
            continue
        cones.append((code, removable_number(c)))
    if len(cones) != {17:786, 18:485, 19:249, 20:109, 21:40}[maximum] or len(exterior) != 1044:
        raise ValueError("unexpected number of catalogue representatives")
    mode_map = mode_map or {}
    default_mode = "capacity-cuts" if maximum <= 18 else "matching-budget" if maximum == 19 else ""
    if checkpoint:
        binary = hashlib.sha256(checker.read_bytes()).hexdigest()
        checkpoint = checkpoint / f"m{maximum}-{binary}"
        checkpoint.mkdir(parents=True, exist_ok=True)

    def check_cone(item):
        code, rank = item
        ws = [name for name, r in exterior if r+rank <= 8]
        mode = mode_map.get(code, default_mode)
        name = code.encode("ascii").hex()+".json"
        imported = None
        for prior_mode, directory in prior_runs:
            if code in mode_map and prior_mode != mode:
                continue
            candidate = directory / (prior_mode+"-"+name)
            if not candidate.is_file():
                candidate = directory / name
            if candidate.is_file():
                mode = prior_mode
                imported = candidate
                break
        if maximum <= 18 and mode not in {"matching-budget","binary-cuts","four-cut","capacity-cuts"}:
            raise ValueError(f"unknown search mode {mode}")
        if checkpoint:
            out = checkpoint / (mode+"-"+name if maximum <= 18 else name)
        if imported:
            stdout, stderr = json.loads(imported.read_text())
        elif checkpoint and out.exists():
            stdout, stderr = json.loads(out.read_text())
        else:
            proc = subprocess.run(
                [checker, "--"+mode] if mode else [checker],
                input="".join(f"{code} {name}\n" for name in ws),
                text=True, capture_output=True, check=True,
            )
            stdout, stderr = proc.stdout, proc.stderr
        lines = [line.split() for line in stdout.splitlines()]
        if [(j, w) for j, w, _, _ in lines] != [(code, w) for w in ws]:
            raise ValueError(f"incomplete output for {code}")
        matches = [w for _, w, success, _ in lines if success == "1"]
        candidates = [list(map(int, line.split()[1:])) for line in stderr.splitlines()
                      if line.startswith("candidate ")]
        if len(matches) != len(candidates) or any(len(c) != 16 for c in candidates):
            raise ValueError(f"invalid candidate data for {code}")
        if any(success not in ("0", "1") or int(nodes) < 1 for _, _, success, nodes in lines):
            raise ValueError(f"unexpected search status for {code}")
        row = dict(cone_removable=rank, exteriors=len(ws), nodes=sum(int(r[3]) for r in lines),
                   candidates=dict(zip(matches, candidates)))
        if maximum <= 19:
            row["pair_output_sha256"] = hashlib.sha256(stdout.encode("ascii")).hexdigest()
        if maximum <= 18:
            row["search_mode"] = mode
        if checkpoint and not imported and not out.exists():
            tmp = out.with_suffix(".tmp")
            tmp.write_text(json.dumps([stdout, stderr]), encoding="ascii")
            tmp.replace(out)
        print(code, rank, len(ws), row["nodes"], len(matches), flush=True)
        return code, row

    with ThreadPoolExecutor(max_workers=jobs) as executor:
        # Large loose-budget cones tend to lie toward the end of the catalogue.
        rows = dict(executor.map(check_cone, reversed(cones) if maximum <= 19 else cones))
        rows = {code: rows[code] for code, _ in cones}
    return dict(neighbourhoods=len(cones), exterior_classes=len(exterior),
                checked_pairs=sum(row["exteriors"] for row in rows.values()),
                search_nodes=sum(row["nodes"] for row in rows.values()),
                surviving_pairs=sum(len(row["candidates"]) for row in rows.values()), rows=rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checker", type=Path)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--maximum", type=int, choices=range(17,22), default=21)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--reuse", nargs=2, action="append", default=[], metavar=("MODE","DIRECTORY"))
    p.add_argument("--check", action="store_true")
    p.add_argument("--save", action="store_true")
    args = p.parse_args()
    path = Path(__file__).with_name(f"m{args.maximum}_seven.json")
    reference = json.loads(path.read_text()) if args.check else {}
    modes = {code:row["search_mode"] for code,row in reference.get("rows",{}).items()
             if "search_mode" in row}
    prior_runs = [(mode, Path(directory)) for mode,directory in args.reuse]
    result = run(args.checker.resolve(), args.jobs, args.maximum, args.checkpoint, prior_runs, modes)
    if args.check and result != reference:
        raise ValueError(f"M={args.maximum} search receipt differs")
    if args.save:
        path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print({k:v for k, v in result.items() if k != "rows"})
