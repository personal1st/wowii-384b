"""Enumerate and certify all nine-vertex neighbourhoods with 27 edges."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import json

import networkx as nx

from m19_base import witness
from q9_m28_catalogue import decode_six, maximum_deletions, removable
from q9_m29_audit import decode, demand, orbit
from q9_m30 import graph6, rows_of


def complement_candidates():
    # In the connected case one cycle edge can be removed to give a tree.
    for tree in nx.nonisomorphic_trees(9):
        f = nx.convert_node_labels_to_integers(tree)
        for x, y in list(nx.non_edges(f)):
            f.add_edge(x, y)
            yield f
            f.remove_edge(x, y)

    # Disconnected with no isolates: components have at most seven vertices.
    blocks = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 7
              and g.number_of_edges() <= 8 and nx.is_connected(g)]

    def assemble(vertices, edges, first, parts):
        if vertices == 0 and edges == 0:
            yield nx.disjoint_union_all(parts)
        for i in range(first, len(blocks)):
            g = blocks[i]
            if len(g) <= vertices and g.number_of_edges() <= edges:
                yield from assemble(vertices-len(g), edges-g.number_of_edges(), i, parts+[g])

    yield from assemble(9, 9, 0, [])


@cache
def neighbourhoods():
    # orbit() reads the adjacency bits by columns of the upper triangle.
    # Complementing its least 36-bit representative gives a graph6 key for J.
    codes = set()
    for f in complement_candidates():
        key, _ = orbit(rows_of(f))
        bits = key ^ ((1 << 36) - 1)
        codes.add("H" + "".join(chr(63 + ((bits >> shift) & 63)) for shift in range(30, -1, -6)))
    return tuple(sorted(codes))


def base_counts(rows):
    values = []
    for mask in rows:
        neighbours = [v for v in range(9) if mask >> v & 1]
        values.append(len(neighbours) + sum(rows[x] >> y & 1 for x, y in combinations(neighbours, 2)))
    return sorted(values)


def screen(codes):
    masses = {}
    ranks = Counter()
    inside = {}
    for code in codes:
        j = decode(code)
        demand(sum(r.bit_count() for r in j) == 54 and all(r.bit_count() < 8 for r in j), code)
        key, mass = orbit(j)
        demand(key not in masses, ("duplicate J", code))
        masses[key] = mass
        counts = base_counts(j)
        record = {"sorted_cone_counts": counts}
        inside[code] = record
        if all(value <= 18+i for i, value in enumerate(counts)):
            cone = nx.from_graph6_bytes(code.encode())
            cone.add_edges_from((v, 9) for v in range(9))
            _, mask, rank = witness(cone)
            rows = [r | 512 for r in j] + [511]
            demand(rank == maximum_deletions(rows) == mask.bit_count() and removable(rows, mask),
                   ("cone witness", code))
            record.update(rank=rank, deletion_mask=mask)
            ranks[rank] += 1
    total = sum((-1)**i * comb(9, i) * comb(comb(9-i, 2), 9) for i in range(10))
    demand(sum(masses.values()) == total, "missing neighbourhoods")
    exteriors = {}
    outside = {}
    outer_ranks = Counter()
    for g in nx.graph_atlas_g():
        if len(g) == 6:
            w = decode_six(graph6(g))
            key, mass = orbit(w)
            demand(key not in exteriors, "duplicate W")
            exteriors[key] = mass
            _, mask, rank = witness(g)
            demand(rank == maximum_deletions(w) == mask.bit_count() and removable(w, mask),
                   ("exterior witness", graph6(g)))
            outside[graph6(g)] = {"rank": rank, "deletion_mask": mask}
            outer_ranks[rank] += 1
    demand(sum(exteriors.values()) == 1 << 15, "missing exteriors")
    fixed = sum(a*b for r, a in ranks.items() for s, b in outer_ranks.items() if r+s >= 9)
    demand((len(masses), total, ranks, fixed) == (369, 42143500, {7: 270, 8: 72}, 47664),
           "unexpected coverage")
    outcomes = Counter()
    for record in inside.values():
        if "rank" not in record:
            continue
        for code, exterior in outside.items():
            if record["rank"] + exterior["rank"] >= 9:
                outcomes["fixed"] += 1
            elif all(row.bit_count() <= 1 for row in decode_six(code)):
                outcomes["matching"] += 1
            else:
                outcomes["nonmatching"] += 1
    demand(outcomes == {"fixed": 47664, "matching": 1368, "nonmatching": 4320}, outcomes)
    return dict(labelled_complements=total, eligible=ranks.total(), pairs=dict(outcomes),
                neighbourhoods=inside, exteriors=outside)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    receipt = Path(__file__).with_name("q9_m27.json")
    result = screen(neighbourhoods())
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.check:
        demand(result == json.loads(receipt.read_bytes()), "stored receipt differs")
    print(result["labelled_complements"], len(result["neighbourhoods"]),
          result["eligible"], result["pairs"])
