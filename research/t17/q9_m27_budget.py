"""Check the four matching exteriors using actual triangle labels of each component."""
import argparse
from collections import Counter
import json
from pathlib import Path

import networkx as nx

from q9_m27_catalogue import neighbourhoods
from q9_m29 import audit_rows, retained_triples
from q9_m29_audit import keeping
from q9_m30 import allowed_rows, attach, bits, minimum_budget, rows_of


def component_options(j, cone, triples, quads):
    """Index all possible components by their effect on retained triples and quadruples."""
    jr = rows_of(j)
    edges = [sum((jr[i] & a).bit_count() for i in bits(a)) // 2 for a in range(512)]

    def supports(sets, k):
        return [sum(1 << i for i, h in enumerate(sets) if (a & h).bit_count() >= k)
                for a in range(512)]

    one_t, two_t = supports(triples, 1), supports(triples, 2)
    one_q, two_q = supports(quads, 1), supports(quads, 2)
    singles = []
    for a in bits(allowed_rows(cone + [0], 10)):
        t = edges[a]
        if 1 <= t < 27:
            singles.append((1 << t, two_t[a], two_q[a], 0, 2*t))

    paired = cone + [1 << 11, 1 << 10]
    options = {}
    for a in bits(allowed_rows(paired, 10)):
        for b in bits(allowed_rows(attach(paired, 10, a), 11)):
            common = (a & b).bit_count()
            t, u = edges[a] + common, edges[b] + common
            if b < a or t == u or min(t, u) < 1 or max(t, u) >= 27:
                continue
            key = ((1 << t) | (1 << u), one_t[a] | one_t[b],
                   one_q[a] | one_q[b], two_q[a] & two_q[b])
            cost = 2*(edges[a] + edges[b]) + common
            options[key] = min(cost, options.get(key, cost))
    return sorted(set(singles), reverse=True), [(*key, cost) for key, cost in options.items()]


def without_quads(options):
    """With only triples in play we need only the minimum cost for each label/signature."""
    compressed = {}
    for labels, triples, _, _, cost in options:
        key = labels, triples
        compressed[key] = min(cost, compressed.get(key, cost))
    return sorted([(*key, 0, 0, cost) for key, cost in compressed.items()], reverse=True)


def minimum_cost_per_label(options):
    cheapest = {}
    for labels, _, _, _, cost in options:
        cheapest[labels] = min(cost, cheapest.get(labels, cost))
    return cheapest


def compatible(singles, pairs, edge_count, budget):
    """Select distinct labels without exceeding the budget or a retained set's capacity."""
    def search(i, start, labels, triples, quads_once, quads_twice, cost):
        if i == 6 - edge_count:
            return True
        use_pair = i < edge_count
        opts = pairs if use_pair else singles
        for j in range(start, len(opts)):
            lab, three, four, twice, price = opts[j]
            if not use_pair and lab.bit_length() - 1 < 6 - edge_count - i:
                break  # the remaining distinct isolate labels must be smaller
            if labels & lab or cost + price > budget or triples & three:
                continue
            if quads_twice & four or quads_once & twice:
                continue
            next_start = j+1 if i+1 < edge_count or i >= edge_count else 0
            if search(i+1, next_start, labels | lab, triples | three,
                      quads_once | four, quads_twice | twice | (quads_once & four), cost+price):
                return True
        return False

    return search(0, 0, 0, 0, 0, 0, 0)


def check_cone(code):
    j = nx.from_graph6_bytes(code.encode())
    d = j.copy()
    d.add_edges_from((9, u) for u in j)
    base = sorted(nx.triangles(d, u) for u in j)
    if any(x > 18+i for i, x in enumerate(base)):
        return None
    budget = sum(range(18, 27)) - sum(base)
    cone = rows_of(d)
    triples = retained_triples(cone)
    singles, pairs = component_options(j, cone, triples, keeping(cone, 4))
    coarse = without_quads(singles), without_quads(pairs)
    singleton_costs = minimum_cost_per_label(singles)
    pair_costs = minimum_cost_per_label(pairs)
    outcomes = []
    for r in range(4):
        lower = minimum_budget([pair_costs]*r + [singleton_costs]*(6-2*r))
        if lower is None or lower > budget:
            outcomes.append("budget")
        elif not compatible(*coarse, r, budget):
            outcomes.append("triples")
        elif not compatible(singles, pairs, r, budget):
            outcomes.append("quadruples")
        else:
            outcomes.append("unresolved")
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--save", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--audit-rows", action="store_true",
                        help="also compare local contact tests with direct retained-set enumeration")
    args = parser.parse_args()
    stats = Counter()
    unresolved = []
    cases = {}
    for code in neighbourhoods():
        outcomes = check_cone(code)
        if outcomes is None:
            continue
        cases[code] = outcomes
        stats.update(outcomes)
        unresolved.extend((code, r) for r, outcome in enumerate(outcomes) if outcome == "unresolved")
    if unresolved:
        raise ValueError(f"unresolved matching cases: {unresolved}")
    if len(cases) != 342 or sum(stats.values()) != 1368:
        raise ValueError(("unexpected coverage", len(cases), stats))
    result = {"stages": dict(stats), "stage_by_matching_size": cases}
    path = Path(__file__).with_suffix(".json")
    if args.save:
        path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and json.loads(path.read_bytes()) != result:
        raise ValueError("matching-budget receipt differs")
    print(f"{len(cases)} cones, {sum(stats.values())} matching cases, {dict(stats)}")
    if args.audit_rows:
        print(audit_rows({"neighbourhoods": dict.fromkeys(cases, {})}))


if __name__ == "__main__":
    main()
