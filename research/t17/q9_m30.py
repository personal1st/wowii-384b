"""Rule out all q=9, M=30 extensions using at most two exterior rows at a time."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

import networkx as nx

from m19_base import witness


WIDTH = 9
ALL = (1 << 512) - 1  # one bit for each nine-bit contact mask
SUPER = [sum(1 << b for b in range(512) if b & a == a) for a in range(512)]
MEETS = [[sum(1 << b for b in range(512) if (b & a).bit_count() >= n)
          for n in range(3)] for a in range(512)]


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph6(graph):
    return nx.to_graph6_bytes(graph, header=False).decode().strip()


def rows_of(graph):
    return [sum(1 << j for j in graph[i]) for i in range(len(graph))]


def attach(rows, v, mask):
    g = rows.copy()
    g[v] |= mask
    for i in bits(mask):
        g[i] |= 1 << v
    return g


def allowed_rows(rows, v):
    """All masks whose addition at exterior v creates no removable nine-set."""
    assert not rows[v] & 511
    legal = ALL
    n = len(rows)
    for kept in combinations(range(n), n - 9):
        k = sum(1 << i for i in kept)
        missing = 0
        need = 0
        for i in bits(((1 << n) - 1) ^ k):
            deficit = 2 - (rows[i] & k).bit_count()
            if deficit <= 0:
                continue
            if i == v:
                need = deficit
            elif k >> v & 1 and i < WIDTH and deficit == 1:
                missing |= 1 << i
            else:
                break
        else:
            # When v is retained it must contact every other deficient point.
            # When v is deleted its own deficit must be supplied by retained cone neighbours.
            forbidden = SUPER[missing] if k >> v & 1 else MEETS[k & 511][need]
            legal &= ~forbidden
            if not legal:
                break
    return legal


def complement_catalogue():
    connected = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 5 and nx.is_connected(g)
                 and g.number_of_edges() <= 4]
    for count in (3, 4):
        for blocks in combinations_with_replacement(connected, count):
            if sum(map(len, blocks)) == 9 and sum(x.number_of_edges() for x in blocks) == 6:
                yield nx.complement(nx.disjoint_union_all(blocks))


def matching_blocks(j, cone):
    """For each set of exterior labels keep its cheapest possible contribution to the cone."""
    jr, cr = rows_of(j), rows_of(cone)
    cost = [sum((jr[i] & a).bit_count() for i in bits(a)) // 2 for a in range(512)]
    single = {}
    for a in bits(allowed_rows(cr + [0], 10)):
        c = cost[a]
        if 1 <= c <= 29:
            single[1 << c] = 2 * c
    # Two exterior vertices 10,11 joined by a matching edge.
    paired = cr + [1 << 11, 1 << 10]
    edge = {}
    for a in bits(allowed_rows(paired, 10)):
        for b in bits(allowed_rows(attach(paired, 10, a), 11)):
            if b < a:
                continue
            common = a & b
            d = common.bit_count()
            t, s = cost[a] + d, cost[b] + d
            if min(t, s) < 1 or max(t, s) > 29 or t == s:
                continue
            labels = (1 << t) | (1 << s)
            expenditure = 2 * (cost[a] + cost[b]) + d
            edge[labels] = min(edge.get(labels, 1000), expenditure)
    return single, edge


def minimum_budget(components):
    dp = {0: 0}
    for component in components:
        nxt = {}
        for used, previous in dp.items():
            for labels, cost in component.items():
                if used & labels:
                    continue
                key = used | labels
                nxt[key] = min(nxt.get(key, 1000), previous + cost)
        dp = nxt
    return min(dp.values(), default=None)


def screen():
    exteriors = [(g, witness(g)[2]) for g in nx.graph_atlas_g() if len(g) == 6]
    classes = {}
    stages = Counter()
    for j in complement_catalogue():
        cone = j.copy()
        cone.add_edges_from((i, 9) for i in range(9))
        base = [nx.triangles(cone, i) for i in range(9)]
        rank = witness(cone)[2]
        budget = 225 - sum(base)  # 21+...+29 minus the initial nine counts
        report = dict(sorted_cone_counts=sorted(base), cone_maximum_deletions=rank, budget=budget)
        classes[graph6(j)] = report
        if any(x > 21 + i for i, x in enumerate(sorted(base))):
            report["excluded_initial_labels"] = True
            continue
        single, edge = matching_blocks(j, cone)
        residual = {}
        for w, outside_rank in exteriors:
            if rank + outside_rank >= 9:
                stages["disjoint_witness"] += 1
                continue
            name = graph6(w)
            if max(dict(w.degree()).values()) <= 1:
                m = w.number_of_edges()
                minimum = minimum_budget([edge] * m + [single] * (6 - 2*m))
                if minimum is not None and minimum <= budget:
                    raise ValueError(f"unresolved matching: {graph6(j)} {name}, {minimum} <= {budget}")
                residual[name] = dict(matching_edges=m, minimum_budget=minimum)
                stages["matching"] += 1
            else:
                g = rows_of(cone) + [a << 10 for a in rows_of(w)]
                for v in range(6):
                    need = max(0, 2 - w.degree(v))
                    if not any(a.bit_count() >= need for a in bits(allowed_rows(g, v+10))):
                        residual[name] = dict(impossible_exterior_vertex=v)
                        stages["single_row"] += 1
                        break
                else:
                    raise ValueError(f"unresolved nonmatching: {graph6(j)} {name}")
        report["residual"] = residual
    return dict(exterior_classes=len(exteriors), neighbourhoods=classes, stages=dict(stages))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = screen()
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    if args.check and result != json.loads(receipt.read_text(encoding="utf-8")):
        raise ValueError("saved q=9, M=30 receipt differs")
    print(len(result["neighbourhoods"]), result["exterior_classes"], result["stages"])
