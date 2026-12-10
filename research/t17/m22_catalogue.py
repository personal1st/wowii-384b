"""Verify both graph catalogues by covering their full labelled spaces."""
import argparse
from itertools import combinations, permutations
import json
from math import comb
from pathlib import Path
import subprocess

import networkx as nx
import numpy as np

from sat_codegree_seeds import seeds


def check_orbits(graphs, n, missing_edges=None):
    pairs = list(combinations(range(n), 2))
    index = {edge: i for i, edge in enumerate(pairs)}
    perms = list(permutations(range(n)))
    transforms = np.array([[1 << index[tuple(sorted((p[a], p[b])))] for p in perms]
                           for a, b in pairs], dtype=np.uint32)
    # A fixed edge count can have over twenty million labelled graphs.
    # Address the graph bitmask directly, keeping one bit per potential code.
    included = np.zeros(((1 << len(pairs)) + 7) // 8, dtype=np.uint8)
    covered = 0
    for graph in graphs:
        # Encode the missing edges for the dense eight-vertex neighbourhoods.
        selected = [i for i, edge in enumerate(pairs)
                    if graph.has_edge(*edge) == (missing_edges is None)]
        if missing_edges is not None and len(selected) != missing_edges:
            raise ValueError("incorrect edge count")
        orbit = np.zeros(len(perms), dtype=np.uint32)
        for i in selected:
            orbit |= transforms[i]
        members = np.unique(orbit)
        slots = members >> 3
        flags = (1 << (members & 7)).astype(np.uint8)
        if np.any(included[slots] & flags):
            raise ValueError("overlapping orbits")
        np.bitwise_or.at(included, slots, flags)
        covered += len(members)
    expected = 2**len(pairs) if missing_edges is None else comb(len(pairs), missing_edges)
    if covered != expected:
        raise ValueError("incomplete labelled coverage")
    return covered


def mu(graph):
    vertices = set(graph)
    for k in range(len(graph)+1):
        for retained in combinations(vertices,k):
            keep = set(retained)
            if all(len(keep.intersection(graph[v]))>=2 for v in vertices-keep):
                return len(graph)-k
    raise AssertionError("the full set is always admissible")


def run(checker=None):
    here = Path(__file__).parent
    prior = json.loads((here/"sat_m22.json").read_text())
    cones = {}
    for code in seeds():
        j = nx.from_graph6_bytes(code.encode())
        if j.number_of_edges()==22:
            cones[code] = j
    exterior = [g for g in nx.graph_atlas_g() if len(g)==7]
    exterior_mass = check_orbits(exterior, 7)
    seed_mass = check_orbits(cones.values(), 8, missing_edges=6)
    outside_rank = [mu(g) for g in exterior]
    initial = {}
    for code,j in cones.items():
        c = j.copy()
        c.add_edges_from((8,v) for v in j)
        base = sorted(nx.triangles(c,v) for v in j)
        if any(x>limit for x,limit in zip(base, range(14,22))):
            continue
        r = mu(c)
        initial[code] = (r, sum(r+s<9 for s in outside_rank))
    if initial!={k:(v["rank"],v["outside_graphs"]) for k,v in prior.items()}:
        raise ValueError("seed identities, ranks or exterior counts differ")
    remaining = [k for k in initial if prior[k]["status"]=="relaxation_survives"]
    summary = dict(exterior_classes=len(exterior), labelled_exteriors=exterior_mass,
                   neighbourhood_classes=len(cones), labelled_neighbourhoods=seed_mass,
                   initial_seed_count=len(initial), remaining_seed_count=len(remaining),
                   remaining_pairs=sum(initial[k][1] for k in remaining))
    if checker is None:
        return summary

    # Recheck the two previously excluded neighbourhoods as well as the ten
    # requested ones. Derive the paired inputs from literal deletion tests.
    labels = [nx.to_graph6_bytes(g, header=False).decode().strip() for g in exterior]
    jobs = [(code,name) for code,(r,_) in initial.items()
            for name,s in zip(labels,outside_rank) if r+s<9]
    process = subprocess.run([checker.resolve()], input="".join(f"{a} {b}\n" for a,b in jobs),
                             text=True, stdout=subprocess.PIPE, check=True)
    results = process.stdout.splitlines()
    if len(results)!=len(jobs):
        raise ValueError("incomplete checker output")
    table = {j:dict(pairs=0, prefixes=0, surviving_pairs=0) for j in initial}
    for (j,w),line in zip(jobs,results):
        seed,outer,status,nodes = line.split()
        if (j,w)!=(seed,outer) or status not in ("1","2") or int(nodes)<1:
            raise ValueError(f"unexpected case result {line}")
        table[j]["pairs"] += 1
        table[j]["prefixes"] += int(nodes)
        table[j]["surviving_pairs"] += int(status=="2")
    if any(row["surviving_pairs"] for row in table.values()):
        raise ValueError("there is an unresolved neighbourhood")
    return dict(catalogue=summary, independently_replayed_pairs=len(jobs), by_seed=table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--checker", type=Path, help="optional witness-replaying audit executable")
    args = parser.parse_args()
    result = run(args.checker)
    path = (Path(__file__).with_suffix(".json") if args.checker is None
            else Path(__file__).with_name("m22_replay.json"))
    if args.save:
        path.write_text(json.dumps(result,indent=2)+"\n", encoding="utf-8")
    if args.check and result!=json.loads(path.read_text()):
        raise ValueError("catalogue receipt differs")
    print(result)
