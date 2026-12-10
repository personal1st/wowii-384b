"""Run the bounded core search starting from the Lean-verified example."""
import argparse
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess


def direct_radius_one(rows):
    """Independent definition-level check of every accepted support at radius 0,1."""
    pairs = list(combinations(range(15),2))
    output = [[0, 0, 0, 0], [0, 0, 0, 0]]
    for flipped in [None, *pairs]:
        h = rows.copy()
        if flipped:
            a,b = flipped
            h[a] ^= 1<<b
            h[b] ^= 1<<a
        stats = output[int(bool(flipped))]
        stats[0] += 1
        triangles = [sum((h[v]&h[u]).bit_count() for u in range(15) if h[v]>>u&1)//2
                     for v in range(15)]
        for a,b in pairs:
            if not h[a]>>b&1:
                continue
            ts = triangles.copy()
            ts[a] += 1
            ts[b] += 1
            if min(ts)<2 or len(set(ts))!=15:
                continue
            stats[1] += 1
            g = [*h, (1<<a)|(1<<b)]
            g[a] |= 1<<15
            g[b] |= 1<<15
            found = False
            for kept in combinations(range(16),7):
                m = sum(1<<v for v in kept)
                if all(m>>v&1 or (m&g[v]).bit_count()>=2 for v in range(16)):
                    found = True
                    break
            if not found:
                raise ValueError("the radius-one control needs individual leaf checks")
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--radius", type=int, default=4, choices=range(6))
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).parent
    seed = json.loads((here/"sharp.json").read_text())
    rows = [x>>2 for x in seed["adjacency_masks"][2:]]
    result = subprocess.run([args.checker.resolve(),str(args.radius)], check=True,
                            input=" ".join(map(str,rows)), text=True, stdout=subprocess.PIPE)
    table = [list(map(int,line.split())) for line in result.stdout.splitlines()]
    if [r[:2] for r in table] != [[k,comb(105,k)] for k in range(args.radius+1)]:
        raise ValueError("Hamming ball coverage")
    low = direct_radius_one(rows)
    if [r[1:] for r in table[:2]] != low[:min(2,len(table))]:
        raise ValueError("radius-one independent control differs")
    receipt = dict(base=seed["graph6"], radius=args.radius,
                   columns=["distance","labelled_cores","17_value_supports",
                            "positive_parts_without_nine","leaf_attachments_without_nine"],
                   rows=table, independent_control_radius=1)
    path = here/"local_core_search.json"
    if args.save:
        path.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    if args.check and receipt!=json.loads(path.read_text()):
        raise ValueError("saved receipt differs")
    print(receipt)
