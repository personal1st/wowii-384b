"""Eight-neighbour seeds of the unique maximum in a reduced 17-point graph."""
import argparse
import json
from collections import Counter
from pathlib import Path

from sat_codegree_seeds import seeds


def census():
    seen = Counter()
    possible = Counter()
    top = []
    for graph in seeds():
        masks = [0]*8
        bits = "".join(f"{ord(c)-63:06b}" for c in graph[1:])
        pos = 0
        for b in range(8):
            for a in range(b):
                if bits[pos]=="1":
                    masks[a] |= 1<<b
                    masks[b] |= 1<<a
                pos += 1
        edges = sum(row.bit_count() for row in masks)//2
        seen[edges] += 1
        if edges<17 or not all(masks):
            continue
        local = [row.bit_count()+sum((row&other).bit_count() for i,other in enumerate(masks)
                                     if row>>i&1)//2 for row in masks]
        if any(value>edges-1-rank for rank,value in enumerate(sorted(local,reverse=True))):
            continue
        possible[edges] += 1
        if edges>=23:
            top.append(dict(edges=edges,graph6=graph,counts=local))
    return dict(graphs=sum(seen.values()),
                admitted_by_maximum={str(k):v for k,v in sorted(possible.items())},
                at_least_23=top)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = census()
    path = Path(__file__).with_suffix(".json")
    if args.check and json.loads(path.read_text())!=result:
        raise ValueError("receipt mismatch")
    if args.save:
        path.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(result)
