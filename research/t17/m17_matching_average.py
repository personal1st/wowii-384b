"""Reproduce the four- and five-point bounds for six exterior graphs at M=17,18."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

import networkx as nx

from sat_codegree_seeds import seeds


def catalogue():
    result = {17: [], 18: []}
    for name in seeds():
        j = nx.from_graph6_bytes(name.encode())
        maximum = j.number_of_edges()
        if maximum not in result or min(dict(j.degree()).values()) == 0:
            continue
        j.add_edges_from((i, 8) for i in range(8))
        lower = sorted(nx.triangles(j, i) for i in range(8))
        if all(x <= maximum-8+i for i, x in enumerate(lower)):
            result[maximum].append(name)
    assert {m: len(group) for m, group in result.items()} == {17: 786, 18: 485}
    return result


def direct(name, k):
    """A separate enumeration for the four timed cases, using Python integers."""
    j = nx.from_graph6_bytes(name.encode())
    maximum = j.number_of_edges()
    rows = [sum(1 << x for x in j[i]) for i in range(8)]
    inside = [sum((a & r).bit_count() for i, r in enumerate(rows) if a >> i & 1) // 2
              for a in range(256)]
    family = [sum(1 << i for i in h) for h in combinations(j, k)
              if all(i in h or len(set(j[i]) & set(h)) >= 2 for i in j)]
    one = [sum(bool(a & h) for h in family) for a in range(256)]
    two = [sum(1 << i for i, h in enumerate(family) if (a & h).bit_count() >= 2)
           for a in range(256)]
    single, pair, leaf = {}, {}, {}
    for a, c in enumerate(inside):
        if 1 <= c < maximum:
            label = 1 << c
            single[label] = min(single.get(label, 100000), two[a].bit_count())
        for t in range(max(1,c), min(maximum-1,c+a.bit_count())+1):
            leaf[1<<t] = min(leaf.get(1<<t,100000),one[a])
        for b in range(a):
            common = (a & b).bit_count()
            x, y = c + common, inside[b] + common
            if x == y or min(x, y) < 1 or max(x, y) >= maximum:
                continue
            label = (1 << x) | (1 << y)
            pair[label] = min(pair.get(label, 100000), one[a | b] + (two[a] & two[b]).bit_count())
    minima = []
    cases = [[single] * (7-2*r) + [pair] * r for r in range(4)]
    cases += [[leaf]*2 + [pair]*2, [leaf]*4 + [pair]]
    for components in cases:
        dp = {0: 0}
        for choices in components:
            nxt = {}
            for occupied, old in dp.items():
                for labels, value in choices.items():
                    if not occupied & labels:
                        key = occupied | labels
                        nxt[key] = min(nxt.get(key, 100000), old + value)
            dp = nxt
        minima.append(min(dp.values(), default=100000))
    return [len(family), *minima]


def collect(checker):
    by_maximum = catalogue()
    codes = [j for group in by_maximum.values() for j in group]
    proc = subprocess.run([checker.resolve()], input="\n".join(codes)+"\n", text=True,
                          stdout=subprocess.PIPE, check=True)
    lines = proc.stdout.splitlines()
    assert len(lines) == len(codes)
    data = {}
    for code, line in zip(codes, lines):
        j, *measurements = line.split()
        assert j == code and len(measurements) == 23
        data[j] = list(map(int, measurements))
    for name in ["GBfnVo", "GreR^W", "GzeR^W", "GloxvK"]:
        four, five = direct(name, 4), direct(name, 5)
        assert four[:5]+five[:5] == data[name][:10]
        assert [four[5],five[5],four[6],five[6]] == data[name][14:18]
    # Directly enumerate all eight possible deletions of a path for every
    # possible truncated contact count on its three vertices.
    for a, c, b in product(range(3), repeat=3):
        strongest = max(s.bit_count() for s in range(8)
                        if all(not s >> i & 1 or t+(adj & ~s).bit_count() >= 2
                               for i, (t,adj) in enumerate(zip((a,c,b),(2,5,2)))))
        assert strongest == (1 + int((a >= 1 and b >= 1) or (c >= 1 and max(a,b) >= 2))
                             + int(min(a,b,c) >= 2))
    result = {}
    for m, group in by_maximum.items():
        rows = {j: data[j] for j in group}
        counts, exact, anchored, exact_anchor, paths = (Counter() for _ in range(5))
        for cells in rows.values():
            for r in range(4):
                if cells[1+r] > 3*cells[0] or cells[6+r] > 4*cells[5]:
                    counts[r] += 1
                    assert cells[10+r] == -1
                elif cells[10+r] > 3*cells[0]:
                    exact[r] += 1
            for i, leaves in enumerate((2,4)):
                if cells[14+2*i] > 3*cells[0] or cells[15+2*i] > 4*cells[5]:
                    anchored[leaves] += 1
                elif cells[18+2*i] > 3*cells[0] or cells[19+2*i] > 4*cells[5]:
                    exact_anchor[leaves] += 1
                elif leaves == 2 and cells[22] > 3*cells[0]:
                    paths[leaves] += 1
        columns = [column for k in (4,5) for column in
                   [f"family_{k}", *(f"minimum_{k}_r{r}" for r in range(4))]]
        columns += [f"triangle_sum_r{r}" for r in range(4)]
        columns += [f"star_{leaves}_minimum_{k}" for leaves in (2,4) for k in (4,5)]
        columns += [f"star_{leaves}_triangle_sum_{k}" for leaves in (2,4) for k in (4,5)]
        columns += ["whole_path_triangle_sum_4"]
        result[str(m)] = dict(seeds=len(rows), average_exclusions=[counts[r] for r in range(4)],
                              extra_triangle_sum_exclusions=[exact[r] for r in range(4)],
                              ruled_out_by_matching_size=[counts[r]+exact[r] for r in range(4)],
                              star_average_exclusions={str(k): anchored[k] for k in (2,4)},
                              star_extra_triangle_sum_exclusions={str(k): exact_anchor[k] for k in (2,4)},
                              whole_path_extra_exclusions=paths[2],
                              star_plus_matching_exclusions={str(k): anchored[k]+exact_anchor[k]+paths[k]
                                                            for k in (2,4)},
                              columns=columns, by_seed=rows)
        assert result[str(m)]["ruled_out_by_matching_size"] == [len(rows)] * 4
        assert result[str(m)]["star_plus_matching_exclusions"] == {"2": len(rows), "4": len(rows)}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = collect(args.checker)
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    if args.check and result != json.loads(receipt.read_text(encoding="utf-8")):
        raise ValueError("matching average receipt differs")
    for m, record in result.items():
        print(m, record["seeds"], record["ruled_out_by_matching_size"], record["star_plus_matching_exclusions"])
