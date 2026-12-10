"""Recompute the boundary example from graph6, using only Python's standard library."""
import argparse
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
EXAMPLES = [(17, "P??G@?WB?hgIGb?xgZxF^fN{", 9, "sharp.json")]


def certificate(order, code, target):
    if ord(code[0])-63 != order:
        raise ValueError("unexpected order")
    rows = [0] * order
    bits = [(ord(ch)-63) >> shift & 1 for ch in code[1:] for shift in range(5,-1,-1)]
    pairs = [(a,b) for b in range(order) for a in range(b)]
    if len(bits) != ((len(pairs)+5)//6)*6 or any(bits[len(pairs):]):
        raise ValueError("malformed edge data")
    edges = []
    for (a,b), value in zip(pairs,bits):
        if value:
            rows[a] |= 1 << b
            rows[b] |= 1 << a
            edges.append([a,b])
    reached = {0}
    while True:
        expanded = reached | {u for v in reached for u in range(order) if rows[v] >> u & 1}
        if expanded == reached:
            break
        reached = expanded
    triangles = [0] * order
    for a,b,c in combinations(range(order),3):
        if rows[a] >> b & rows[a] >> c & rows[b] >> c & 1:
            for v in (a,b,c):
                triangles[v] += 1
    if len(reached) != order or len(set(triangles)) != order:
        raise ValueError("connectivity or triangle diversity failed")
    histogram = []
    witness = ()
    for size in range(order+1):
        count = 0
        for group in combinations(range(order),size):
            mask = sum(1 << v for v in group)
            if all((rows[v] & ~mask).bit_count() >= 2 for v in group):
                count += 1
                if size > len(witness):
                    witness = group
        histogram.append(count)
    if len(witness) != target:
        raise ValueError(f"observed maximum {len(witness)}, expected {target}")
    return {
        "order": order, "size": len(edges), "graph6": code, "triangles_per_vertex": triangles,
        "adjacency_masks": rows, "edges": sorted(edges), "subsets_checked": 2**order,
        "removable_subset_counts_by_size": histogram, "maximum_removable_set": list(witness),
        "minimum_2_dominating_set": sorted(set(range(order)) - set(witness)),
    }


def check_extensions_of_previous_example():
    previous = json.loads((HERE.parent / "t15" / "sharp.json").read_bytes())
    rows = previous["adjacency_masks"]
    n = len(rows)
    keeps = []
    for group in combinations(range(n),7):
        mask = sum(1 << v for v in group)
        if all(mask >> v & 1 or (row & mask).bit_count() >= 2 for v,row in enumerate(rows)):
            keeps.append(mask)
    pairs = {(a,b) for a,b in combinations(range(n),2)
             if all((mask >> a & mask >> b & 1) == 0 for mask in keeps)}
    if len(keeps) != 126 or pairs != {(2,10),(6,7),(6,10),(6,11),(6,13)}:
        raise ValueError("different eight-point witness family on the previous example")
    if any(not any(mask >> v & 1 for mask in keeps) for v in range(n)):
        raise ValueError("some vertex is omitted by all minimum retained sets")
    if any({(a,b),(b,c),(a,c)} <= pairs for a,b,c in combinations(range(n),3)):
        raise ValueError("found compatible triple")
    triangle_pairs = {(a,b) for a,b in pairs if rows[a] >> b & 1}
    if triangle_pairs != pairs - {(6,10)}:
        raise ValueError("unexpected seed edges among compatible pairs")
    print("15-vertex seed: 126 minimum retained sets, 5 compatible pairs, 4 seed edges, 0 compatible triples")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    check_extensions_of_previous_example()
    for n, code, target, name in EXAMPLES:
        result = certificate(n,code,target)
        body = (json.dumps(result,indent=2)+"\n").encode()
        path = HERE/name
        if args.check:
            if path.read_bytes() != body:
                raise SystemExit(f"saved certificate differs: {name}")
        else:
            path.write_bytes(body)
        print(f"{name}: {2**n:,} subsets, maximum {target}, {result['removable_subset_counts_by_size'][target]} optimal")
