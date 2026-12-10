"""Check the cone capacity bound on the pair lists and independently on every six-leaf star."""
import argparse
import json
from pathlib import Path
import subprocess

import networkx as nx

from m22_catalogue import mu


def star_bound(code):
    """Use just four retained base points and an unconditioned star centre."""
    j = nx.from_graph6_bytes(code.encode())
    rows = [sum(1 << v for v in j[u]) for u in range(8)]
    sets = [k for k in range(256) if k.bit_count() == 4 and
            all(k >> i & 1 or (rows[i] & k).bit_count() >= 2 for i in range(8))]
    maximum = j.number_of_edges()
    by_label = [10000] * (maximum - 1)
    for a in range(1, 256):
        edges = sum((a & rows[i]).bit_count() for i in range(8) if a >> i & 1) // 2
        hits = sum(bool(a & k) for k in sets)
        for t in range(max(1, edges), min(maximum - 1, edges + a.bit_count()) + 1):
            by_label[t-1] = min(by_label[t-1], hits)
    return sum(sorted(by_label)[:6]) > 3 * len(sets)


def run(executable, maximum):
    directory = Path(__file__).resolve().parent
    catalogue = json.loads((directory / f"m{maximum}_incidence.json").read_bytes())
    exterior = [(nx.to_graph6_bytes(w, header=False).decode().strip(), mu(w))
                for w in nx.graph_atlas_g() if len(w) == 7]
    pairs = [(j, w) for j, row in catalogue["by_seed"].items() for w, removable in exterior
             if row["cone_rank"] + removable < 9]
    assert len(pairs) == catalogue["summary"]["checked_pairs"]
    request = "".join(f"{j} {w}\n" for j, w in pairs)
    output = subprocess.run([executable], input=request, text=True, capture_output=True, check=True)
    excluded = {j: [] for j in catalogue["by_seed"]}
    for (j, w), line in zip(pairs, output.stdout.splitlines(), strict=True):
        a, b, flag = line.split()
        if (a, b) != (j, w) or flag not in ("0", "1"):
            raise ValueError(line)
        if flag == "1":
            excluded[j].append(w)
    direct = [j for j in excluded if star_bound(j)]
    assert all("F??Fw" in excluded[j] for j in direct)
    total = sum(map(len, excluded.values()))
    additional = sum(len(set(catalogue["by_seed"][j]["unresolved"]) & set(ws))
                     for j, ws in excluded.items())
    return dict(maximum=maximum, pairs=len(pairs), capacity_exclusions=total,
                additional_to_incidence=additional, direct_star_exclusions=len(direct),
                all_star_exclusions=sum("F??Fw" in ws for ws in excluded.values()), excluded=excluded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--maximum", type=int, choices=(17, 18, 19), required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run(args.executable.resolve(), args.maximum)
    path = Path(__file__).with_name(f"m{args.maximum}_exterior_capacity.json")
    if args.save:
        path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    if args.check and result != json.loads(path.read_bytes()):
        raise ValueError("capacity receipt differs")
    print({k: v for k, v in result.items() if k != "excluded"})
