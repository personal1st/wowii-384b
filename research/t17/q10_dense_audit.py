"""Independently check the ten-vertex complements using the two largest outside labels."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


def verify(code, maximum):
    missing = nx.from_graph6_bytes(code.encode())
    if (len(missing) != 10 or missing.number_of_edges() != 45-maximum or
            min(dict(missing.degree()).values()) < 2):
        raise ValueError(("wrong complement", code))
    base = set(missing)
    adj = [base - {v} - set(missing[v]) | {10} for v in range(10)] + [base]
    if any(len(a & b) >= 8 for a, b in combinations(adj, 2)):
        return "eight_common_neighbours"

    def retained(size):
        results = []
        for vertices in combinations(range(11), size):
            kept = set(vertices)
            if all(v in kept or len(kept & neighbours) >= 2 for v, neighbours in enumerate(adj)):
                results.append(kept)
        return results

    triples = retained(3)
    if not triples:
        raise ValueError(("no triple", code))
    uncovered = base - set.union(*triples)

    def cost(vertices):
        return sum(y in adj[x] for x, y in combinations(vertices, 2))

    # Both endpoints of a matching edge have all their contacts in uncovered.
    edge_labels = set()
    if cost(uncovered):
        choices = [set(a) for k in range(len(uncovered)+1) for a in combinations(uncovered, k)]
        for a, b in combinations(choices, 2):
            x, y = cost(a)+len(a & b), cost(b)+len(a & b)
            if min(x, y) > 0 and x != y:
                edge_labels.update((x, y))

    # Every contact set of an isolate is a clique in this compatibility graph.
    compatible = nx.Graph()
    compatible.add_nodes_from(base)
    for x, y in combinations(base, 2):
        if len(adj[x] & adj[y]) < 7 and not any(x in k and y in k for k in triples):
            compatible.add_edge(x, y)
    isolated = []
    for clique in nx.enumerate_all_cliques(compatible):
        label = cost(clique)
        if label > 0:
            isolated.append((label, set(clique)))
    if len({t for t, _ in isolated} | edge_labels) < 5:
        return "fewer_than_five_labels"
    if edge_labels:
        raise ValueError(("matching edge survives", code))
    # At least two of five distinct positive integers are >= 4. Check just
    # those two, keeping whichever four cone vertices support both.
    quads = retained(4)
    high = [(t, a) for t, a in isolated if t >= 4]
    for (s, a), (t, b) in combinations(high, 2):
        if s != t and not any(len(a & k) >= 2 and len(b & k) >= 2 for k in quads):
            raise ValueError(("compatible high-label contacts", code, s, a, t, b))
    return "two_largest_labels"


if __name__ == "__main__":
    report = json.loads(Path(__file__).with_name("q10_dense.json").read_bytes())
    expected = {34: (39, 0), 33: (332, 0), 32: (1983, 4), 31: (8699, 430)}
    for m, (size, pairs) in expected.items():
        codes = [f for group in report[str(m)]["complements_by_reason"].values() for f in group]
        if len(codes) != size or len(set(codes)) != size:
            raise ValueError(("wrong class count", m))
        counts = Counter(verify(code, m) for code in codes)
        if counts["two_largest_labels"] != pairs:
            raise ValueError(("unexpected number of high-label checks", m, counts))
        print(f"M={m}: {size} complements verified, {dict(counts)}")
