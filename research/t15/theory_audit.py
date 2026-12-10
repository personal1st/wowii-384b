"""Check structural pruning against actual completions, and the dissociation lemma."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx


HERE = Path(__file__).resolve().parent


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def as_rows(g):
    return [sum(1 << v for v in g[u]) for u in range(len(g))]


def removable(rows, s):
    return all((rows[i] & ~s).bit_count() >= 2 for i in bits(s))


def dissociation_check():
    count = optima = 0
    gap = Counter()
    for g in nx.graph_atlas_g():
        rows = as_rows(g)
        full = (1 << len(g)) - 1
        scores = {}
        mu = 0
        for s in range(full + 1):
            if removable(rows, s):
                mu = max(mu, s.bit_count())
            degrees = [(rows[i] & s).bit_count() for i in bits(s)]
            if max(degrees, default=0) <= 1:
                scores[s] = (len(degrees), -sum(degrees))
        best = max(scores.values())
        for s, score in scores.items():
            if score == best:
                assert removable(rows, full ^ s)
                optima += 1
        gap[mu - (len(g) - best[0])] += 1
        count += 1
    return {"atlas_graphs": count, "extremal_sets": optima, "mu_minus_bound": dict(sorted(gap.items()))}


def triangles(rows, vertices):
    counts = {}
    for i in bits(vertices):
        neighbours = rows[i] & vertices
        counts[i] = sum((rows[j] & neighbours).bit_count() for j in bits(neighbours)) // 2
    return counts


def forced(rows, vertices, counts):
    return {i for i in bits(vertices) if (rows[i] & vertices).bit_count() >= 3
            or ((rows[i] & vertices).bit_count() == 2 and not counts[i])}


def match(ranges, unavailable):
    used = set(unavailable)
    for lo, hi in sorted(ranges, key=lambda interval: interval[1]):
        for v in range(max(2, lo), hi + 1):
            if v not in used:
                used.add(v)
                break
    return used


def audit(g):
    rows, n = as_rows(g), len(g)
    full = (1 << n) - 1
    tau = triangles(rows, full)
    high = {i for i, r in enumerate(rows) if r.bit_count() >= 3}
    h = len(high)
    mu = max(s.bit_count() for s in range(full + 1) if removable(rows, s))
    delta = 2 * mu - h
    needed = len({v for v in tau.values() if v >= 2})
    mx = max(tau.values())
    assert min(tau.values()) > 0 and delta >= 0
    assert all(rows[i] & rows[j] for i, r in enumerate(rows) for j in bits(r))
    stats = Counter()
    for p in range(1, full + 1):
        lower = triangles(rows, p)
        f = forced(rows, p, lower)
        assert f <= high
        fmask = sum(1 << i for i in f)
        base = triangles(rows, fmask)
        free = h - len(f)
        ranges = []
        for i in f:
            top = min(mx, base[i] + free * (rows[i] & fmask).bit_count()
                      + free * (free - 1) // 2 + 1 + delta)
            assert lower[i] <= tau[i] <= top
            ranges.append((lower[i], top))
        assert len(match(ranges, ())) + free >= needed
        stats["induced_seeds"] += 1
        outside = full ^ p
        if any((rows[i] & outside).bit_count() >= 2 for i in bits(outside)):
            continue
        pieces = []
        remaining = outside
        while remaining:
            i = next(bits(remaining))
            part = 1 << i | (rows[i] & outside)
            remaining &= ~part
            lows = [j for j in bits(part) if j not in high]
            support = (rows[lows[0]] & p) if lows else 0
            local = triangles(rows, p | part)
            # Pair with two low vertices is necessarily a pendant triangle.
            pieces.append((part, support, int(len(lows) == 2), local))
        assert len(pieces) <= mu
        stats["matching_exteriors"] += 1
        for used in range(len(pieces) + 1):
            for chosen in combinations(range(len(pieces)), used):
                q, supports, deficit, fixed = p, 0, 0, set()
                for j in chosen:
                    part, supp, penalty, _ = pieces[j]
                    q |= part
                    deficit += penalty + (supports & supp).bit_count()
                    supports |= supp
                    fixed.update(tau[i] for i in bits(part) if tau[i] >= 2)
                assert deficit <= delta
                high_out = len(high.intersection(bits(q ^ p)))
                assert high_out - len(fixed) <= h - needed
                next_types = [piece for j, piece in enumerate(pieces) if j not in chosen]
                slots = len(next_types)
                given = set(fixed)
                for part, _, _, _ in next_types:
                    given.update(tau[i] for i in bits(part) if tau[i] >= 2)
                partial = triangles(rows, q)
                ff = forced(rows, q, partial).intersection(bits(p))
                ranges = {}
                for i in bits(p):
                    changes = [(local[i] - lower[i] - ((supp >> i) & 1), (supp >> i) & 1)
                               for _, supp, _, local in next_types]
                    old = partial[i]
                    top = min(mx, old + slots * max((a for a, _ in changes), default=0)
                              + min(1 + delta, slots * max((b for _, b in changes), default=0)))
                    assert old <= tau[i] <= top
                    ranges[i] = (old, top)
                assert len(match(ranges.values(), given)) >= needed
                assert len(match((ranges[i] for i in ff), fixed)) + h - high_out - len(ff) >= needed
                stats["extension_prefixes"] += 1
                if deficit:
                    stats["positive_endpoint_deficit"] += 1
    return {"order": n, "high": h, "mu": mu, "delta": delta,
            "distinct_at_least_two": needed, **dict(sorted(stats.items()))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    results = {"dissociation": dissociation_check(), "extension_controls": {}}
    cases = {"K4": nx.complete_graph(4), "diamond": nx.diamond_graph(),
             "two_ears_sharing_one_endpoint": nx.from_graph6_bytes(b"Djs"),
             "pendant_triangle": nx.from_graph6_bytes(b"Fl{GW")}
    for name in ("threshold14", "sharp"):
        data = json.loads((HERE / (name + ".json")).read_bytes())
        raw = nx.from_graph6_bytes(data["graph6"].encode("ascii"))
        positive = nx.Graph()
        positive.add_edges_from((i, j) for i, j in raw.edges() if set(raw[i]) & set(raw[j]))
        cases[name] = nx.convert_node_labels_to_integers(positive, ordering="sorted")
    for name, g in cases.items():
        results["extension_controls"][name] = audit(g)
    result = json.dumps(results, indent=2) + "\n"
    output = HERE / "theory_audit.json"
    if args.check:
        assert output.read_bytes() == result.encode()
    else:
        output.write_bytes(result.encode())
    print(result, end="")


if __name__ == "__main__":
    main()
