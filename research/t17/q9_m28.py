"""Certify the degree-nine maximum-28 branch on sixteen distinct positive counts."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx

from m19_base import witness
from q9_m29 import audit_rows, check_matching, matching_options, retained_triples, supported_pair
from q9_m30 import graph6, rows_of


def neighbourhoods(atlas):
    """J has 28 edges. Its isolate-free complement has nine vertices and eight edges."""
    for tree in nx.nonisomorphic_trees(9):
        yield nx.complement(nx.convert_node_labels_to_integers(tree))

    # In the disconnected case, every component has order 2..7, and another
    # component uses at least one of the eight available edges.
    blocks = [g for g in atlas if 2 <= len(g) <= 7 and g.number_of_edges() <= 7
              and nx.is_connected(g)]

    def choose(order, size, start, used):
        if order == 0 and size == 0:
            yield nx.complement(nx.disjoint_union_all(used))
        for i in range(start, len(blocks)):
            g = blocks[i]
            if len(g) <= order and g.number_of_edges() <= size:
                yield from choose(order-len(g), size-g.number_of_edges(), i, used+[g])

    yield from choose(9, 8, 0, [])


def cone_data(j):
    cone = j.copy()
    cone.add_edges_from((i, 9) for i in j)
    counts = sorted(nx.triangles(cone, i) for i in j)
    _, mask, rank = witness(cone)
    return rows_of(cone), counts, mask, rank


def nonmatching_witness(w, bad):
    """Describe a uniform contradiction for these six-point exterior edges."""
    if not bad:
        return dict(rule="covered_pair", exterior_vertices=supported_pair(w))

    # On the residual cones every point is covered and the bad-pair graph is
    # triangle-free. The caller verifies both hypotheses for the actual cone.
    for x in w:
        for y in w:
            if x == y:
                continue
            dx = w.degree(x) - int(y in w[x])
            dy = w.degree(y) - int(x in w[y])
            if dx >= 2 and (dy >= 2 or (dy == 1 and w.degree(y) == 1)):
                return dict(rule="fixed_or_leaf_pair", exterior_vertices=[x, y])

    high = [v for v in w if w.degree(v) >= 2]
    isolates = [v for v in w if w.degree(v) == 0]
    if len(isolates) >= 2:
        # Each isolate must attach to a clique of bad pairs, hence at most two
        # J vertices. Its positive triangle label would have to be one.
        return dict(rule="equal_isolate_labels", exterior_vertices=[high[0], *isolates[:2]])

    for leaves in combinations([v for v in w if w.degree(v) == 1], 3):
        if not w.subgraph(leaves).number_of_edges():
            # Choose a J neighbour of each leaf. Coincident choices are covered
            # by a triple; three distinct choices have a covered pair.
            return dict(rule="three_leaves", exterior_vertices=list(leaves))
    raise ValueError(f"no nonmatching certificate for {graph6(w)}")


def screen():
    atlas = nx.graph_atlas_g()
    exteriors = [(graph6(w), w, *witness(w)[1:]) for w in atlas if len(w) == 6]
    stages = Counter()
    classes = {}
    for j in neighbourhoods(atlas):
        code = graph6(j)
        if code in classes:
            raise ValueError(f"duplicate neighbourhood {code}")
        rows, counts, mask, rank = cone_data(j)
        budget = sum(range(19, 28))-sum(counts)
        row = dict(base_counts=counts, cone_rank=rank, cone_deletion_mask=mask, budget=budget)
        classes[code] = row
        if any(x > 19+i for i, x in enumerate(counts)):
            row["excluded_initial_labels"] = True
            continue
        triples = retained_triples(rows)
        bad = [(p, q) for p, q in combinations(j, 2)
               if not any(h >> p & 1 and h >> q & 1 for h in triples)]
        bad_set = set(bad)
        if rank < 8:
            if any(not any(h >> p & 1 for h in triples) for p in j):
                raise ValueError(f"uncovered vertex at {code}")
            if any(all(pair in bad_set for pair in combinations(s, 2)) for s in combinations(j, 3)):
                raise ValueError(f"triangle of bad pairs at {code}")
        row.update(retained_triples=len(triples), bad_pairs=[list(p) for p in bad],
                   fixed_witnesses=[], nonmatching={}, matching={})
        singles, edges = matching_options(j, rows, triples)
        # The shared M=29 generator allows label 28. In this branch only the
        # apex can bear it. Label sets are represented as bit masks.
        singles = {labels: opts for labels, opts in singles.items() if labels < (1 << 28)}
        edges = {labels: opts for labels, opts in edges.items() if labels < (1 << 28)}
        for name, w, _, outside_rank in exteriors:
            if rank + outside_rank >= 9:
                stages["fixed_witness"] += 1
                row["fixed_witnesses"].append(name)
            elif max(dict(w.degree()).values()) >= 2:
                result = nonmatching_witness(w, bad)
                row["nonmatching"][name] = result
                stages[result["rule"]] += 1
            else:
                r = w.number_of_edges()
                result = check_matching(singles, edges, r, budget)
                row["matching"][name] = dict(edges=r, **result)
                stages["joint_triples" if result["joint_prefixes"] else "matching_budget"] += 1

    admitted = sum("excluded_initial_labels" not in rec for rec in classes.values())
    if (len(classes), admitted, len(exteriors)) != (124, 109, 156) or sum(stages.values()) != 109*156:
        raise ValueError("unexpected catalogue coverage")
    return dict(all_neighbourhoods=len(classes), eligible_neighbourhoods=admitted,
                exterior_classes=len(exteriors), exterior_graph6=[name for name, *_ in exteriors],
                exterior_deletion_mask={name: mask for name, _, mask, _ in exteriors},
                stages=dict(stages), neighbourhoods=classes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--audit-rows", action="store_true",
                        help="compare local bit-mask tests with direct deletion enumeration")
    args = parser.parse_args()
    result = screen()
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and result != json.loads(receipt.read_bytes()):
        raise ValueError("saved q=9, M=28 receipt differs")
    print(result["all_neighbourhoods"], result["eligible_neighbourhoods"],
          result["exterior_classes"], result["stages"])
    if args.audit_rows:
        print(audit_rows(result))
