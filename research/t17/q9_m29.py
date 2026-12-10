"""Check the degree-nine, maximum-29 branch on sixteen distinct positive counts."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx

from m19_base import witness
from q9_m30 import allowed_rows, attach, bits, graph6, minimum_budget, rows_of


def neighbourhoods(atlas):
    # A seven-edge graph on nine vertices has at least two components.
    # With no isolates, each component has at most seven vertices and six edges.
    blocks = [g for g in atlas if 2 <= len(g) <= 7 and g.number_of_edges() <= 6
              and nx.is_connected(g)]

    def choose(order, size, start, used):
        if order == 0 and size == 0:
            yield nx.complement(nx.disjoint_union_all(used))
        for i in range(start, len(blocks)):
            g = blocks[i]
            if len(g) <= order and g.number_of_edges() <= size:
                yield from choose(order-len(g), size-g.number_of_edges(), i, used+[g])

    return choose(9, 7, 0, [])


def retained_triples(cone):
    """All three-point sets supporting deletion of the other seven cone points."""
    return [h for h in range(1 << 10) if h.bit_count() == 3 and
            all(h >> i & 1 or (row & h).bit_count() >= 2 for i, row in enumerate(cone))]


def supported_pair(w):
    """Find two exterior vertices needing at most two specified cone contacts in total."""
    for x, y in combinations(w, 2):
        needed = [max(0, 2-len(set(w[u])-{x, y})) for u in (x, y)]
        if sum(needed) <= 2 and all(n <= max(0, 2-w.degree(u)) for n, u in zip(needed, (x, y))):
            return [x, y]
    raise ValueError(f"no two-vertex exterior witness for {graph6(w)}")


def matching_options(j, cone, triples):
    """Minimum inner cost indexed by the exact label set and triple-support mask of each block."""
    rows = rows_of(j)
    cost = [sum((rows[i] & a).bit_count() for i in bits(a)) // 2 for a in range(512)]
    once = [sum(1 << i for i, h in enumerate(triples) if h & a) for a in range(512)]
    twice = [sum(1 << i for i, h in enumerate(triples) if (h & a).bit_count() >= 2)
             for a in range(512)]
    singles, edges = {}, {}

    def record(table, labels, support, value):
        by_support = table.setdefault(labels, {})
        by_support[support] = min(value, by_support.get(support, value))

    for a in bits(allowed_rows(cone + [0], 10)):
        t = cost[a]
        if 0 < t < 29:
            record(singles, 1 << t, twice[a], 2*t)

    pair = cone + [1 << 11, 1 << 10]
    for a in bits(allowed_rows(pair, 10)):
        for b in bits(allowed_rows(attach(pair, 10, a), 11)):
            d = (a & b).bit_count()
            t, u = cost[a] + d, cost[b] + d
            if b < a or t == u or min(t, u) < 1 or max(t, u) >= 29:
                continue
            # Both ends supported by the same triple would already give nine deletions.
            if twice[a] & twice[b]:
                raise AssertionError("the local pair checker accepted an explicit nine-deletion")
            record(edges, (1 << t) | (1 << u), once[a] | once[b], 2*(cost[a]+cost[b])+d)
    return singles, edges


def ordered_options(table):
    return sorted((value, labels, support)
                  for labels, entries in table.items() for support, value in entries.items())


def check_matching(singles, edges, edge_count, budget):
    """Return the coarse lower bound and the number of prefixes of the finer disjoint search."""
    single_min = {labels: min(entries.values()) for labels, entries in singles.items()}
    edge_min = {labels: min(entries.values()) for labels, entries in edges.items()}
    lower = minimum_budget([edge_min]*edge_count + [single_min]*(6-2*edge_count))
    if lower is None or lower > budget:
        return dict(minimum_cost_without_triple_constraints=lower, joint_prefixes=0)

    components = [ordered_options(edges)]*edge_count + [ordered_options(singles)]*(6-2*edge_count)
    prefixes = 0

    def search(i, start, labels, support, cost):
        nonlocal prefixes
        prefixes += 1
        if i == len(components):
            raise ValueError("surviving component combination requires a full graph check")
        options = components[i]
        for index in range(start, len(options)):
            price, values, hits = options[index]
            if cost + price > budget:
                break
            if labels & values or support & hits:
                continue
            # Components of the same type may be ordered. Repeating an option repeats a label.
            same_type_next = i + 1 < edge_count or i >= edge_count
            search(i+1, index+1 if same_type_next else 0, labels | values, support | hits,
                   cost+price)

    search(0, 0, 0, 0, 0)
    return dict(minimum_cost_without_triple_constraints=lower, joint_prefixes=prefixes)


def screen():
    atlas = nx.graph_atlas_g()
    exteriors = [(w, witness(w)[2]) for w in atlas if len(w) == 6]
    stages = Counter()
    classes = {}
    for j in neighbourhoods(atlas):
        code = graph6(j)
        if code in classes:
            raise ValueError("duplicate graph encoding")
        cone = j.copy()
        cone.add_edges_from((i, 9) for i in range(9))
        counts = sorted(nx.triangles(cone, i) for i in j)
        rank = witness(cone)[2]
        budget = sum(range(20, 29)) - sum(counts)
        record = dict(base_counts=counts, cone_rank=rank, budget=budget)
        classes[code] = record
        if any(a > 20+i for i, a in enumerate(counts)):
            record["excluded_initial_labels"] = True
            continue
        cone_rows = rows_of(cone)
        triples = retained_triples(cone_rows)
        pairs_covered = sum(any(h & (1 << p) and h & (1 << q) for h in triples)
                            for p, q in combinations(j, 2))
        record.update(retained_triples=len(triples), pairs_covered=pairs_covered,
                      fixed_witnesses=0, nonmatching={}, matching={})
        singles, edges = matching_options(j, cone_rows, triples)
        for w, outside_rank in exteriors:
            name = graph6(w)
            if rank + outside_rank >= 9:
                stages["fixed_witness"] += 1
                record["fixed_witnesses"] += 1
            elif max(dict(w.degree()).values()) >= 2:
                if pairs_covered != 36:
                    raise ValueError("the nonmatching argument needs coverage of all inner pairs")
                record["nonmatching"][name] = supported_pair(w)
                stages["two_exterior_vertices"] += 1
            else:
                r = w.number_of_edges()
                result = check_matching(singles, edges, r, budget)
                record["matching"][name] = dict(edges=r, **result)
                stages["joint_triples" if result["joint_prefixes"] else "matching_budget"] += 1
    admitted = sum("excluded_initial_labels" not in row for row in classes.values())
    if (len(classes), admitted, len(exteriors)) != (33, 29, 156) or sum(stages.values()) != 29*156:
        raise ValueError("unexpected catalogue coverage")
    return dict(all_neighbourhoods=len(classes), eligible_neighbourhoods=admitted,
                exterior_classes=len(exteriors), stages=dict(stages), neighbourhoods=classes)


def audit_rows(result):
    """Compare the batched nine-deletion test with literal retained subsets on small graphs."""
    tested = accepted = 0
    for code, report in result["neighbourhoods"].items():
        if report.get("excluded_initial_labels"):
            continue
        cone = nx.from_graph6_bytes(code.encode())
        cone.add_edges_from((i, 9) for i in range(9))
        rows = rows_of(cone)
        pair = rows + [1 << 11, 1 << 10]
        cases = [(rows + [0], 10)]
        cases.extend((attach(pair, 10, a), 11) for a in (3, 56, 173))
        for graph, vertex in cases:
            legal = allowed_rows(graph, vertex)
            n = len(graph)
            cuts = [(sum(1 << i for i in kept), [i for i in range(n) if i not in kept])
                    for kept in combinations(range(n), n-9)]
            for mask in range(512):
                complete = attach(graph, vertex, mask)
                has_nine = any(all((complete[x] & k).bit_count() >= 2 for x in deleted)
                               for k, deleted in cuts)
                if has_nine == bool(legal & (1 << mask)):
                    raise ValueError(f"local witness disagreement at {code}, mask {mask}")
                tested += 1
                accepted += not has_nine
    return dict(tested=tested, without_nine=accepted, with_nine=tested-accepted)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-rows", action="store_true",
                        help="also compare the local mask test against direct subset enumeration")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = screen()
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and result != json.loads(receipt.read_bytes()):
        raise ValueError("saved q=9, M=29 receipt differs")
    print(result["all_neighbourhoods"], result["eligible_neighbourhoods"],
          result["exterior_classes"], result["stages"])
    if args.audit_rows:
        print(audit_rows(result))
