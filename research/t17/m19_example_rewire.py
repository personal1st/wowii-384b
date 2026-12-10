"""Rebuild graphs from masks, verify positive witnesses and reconcile all nine cuts."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess


def vertices(mask):
    return [v for v in range(17) if mask >> v & 1]


def evaluate(output, source):
    rows, centre = source["adjacency_masks"], source["centre"]
    neighbours = vertices(rows[centre])
    assert len(neighbours) == 9 and len(rows) == 17
    cut_data = {}
    for cut in neighbours:
        inner = [v for v in neighbours if v != cut]
        edges = list(combinations(inner, 2))
        original = sum(1 << e for e, (i, j) in enumerate(edges) if rows[i] >> j & 1)
        cut_data[cut] = dict(edges=edges, original=original, used={}, counts=Counter(),
                             extensions=Counter(), examples=[], total=None)

    for line in output.splitlines():
        word, tail = line.split(" ", 1)
        cut, *values = map(int, tail.split())
        entry = cut_data[cut]
        if word == "end":
            total, only_add = values
            assert entry["total"] is None
            assert total == comb(28, 9)
            assert only_add == comb(28 - entry["original"].bit_count(), 9)
            entry["total"], entry["only_add"] = total, only_add
            continue
        assert word == "graph" and entry["total"] is None
        omitted, degree, connected, maximum, witness = values
        assert omitted < (1 << 28) and omitted.bit_count() == 9 and omitted not in entry["used"]
        entry["used"][omitted] = (degree, connected, maximum)
        g = rows.copy()
        g[cut] &= ~(1 << centre)
        g[centre] &= ~(1 << cut)
        for e, (i, j) in enumerate(entry["edges"]):
            if omitted >> e & 1:
                g[i] &= ~(1 << j)
                g[j] &= ~(1 << i)
            else:
                g[i] |= 1 << j
                g[j] |= 1 << i
        t = [sum((g[v] & g[u]).bit_count() for u in vertices(g[v])) // 2 for v in range(17)]
        assert len(set(t)) == 17 and max(t) == t[centre] == 19
        assert g[centre].bit_count() == 8
        assert degree == sum(bool(g[centre] & g[v]) for v in vertices(g[centre]))
        seen = {0}
        frontier = [0]
        while frontier:
            for v in vertices(g[frontier.pop()]):
                if v not in seen:
                    seen.add(v)
                    frontier.append(v)
        assert connected == (len(seen) == 17)
        assert witness.bit_count() == maximum and all((g[v] & ~witness).bit_count() >= 2
                                                      for v in vertices(witness))
        key = (degree, connected, maximum)
        entry["counts"][key] += 1
        if not omitted & entry["original"]:
            entry["extensions"][key] += 1
        if maximum <= 9 and connected:
            entry["examples"].append(dict(adjacency_masks=g, omitted=omitted, witness=vertices(witness),
                                          maximum=maximum, positive_degree=degree, triangle_counts=t))

    def distribution(counts):
        return [dict(positive_degree=d, connected=bool(c), maximum=m, graphs=n)
                for (d, c, m), n in sorted(counts.items())]

    cases = []
    counts, ext = Counter(), Counter()
    for cut, entry in cut_data.items():
        assert entry["total"] is not None
        counts.update(entry["counts"])
        ext.update(entry["extensions"])
        signatures = "".join(f"{mask} {degree} {connected} {maximum}\n"
                             for mask, (degree, connected, maximum) in sorted(entry["used"].items()))
        cases.append(dict(cut_neighbour=cut, labelled_variants=entry["total"],
                          addition_only_variants=entry["only_add"], spectrum_matches=len(entry["used"]),
                          qualifying_mask_and_maximum_sha256=sha256(signatures.encode("ascii")).hexdigest(),
                          distribution=distribution(entry["counts"]), addition_only=distribution(entry["extensions"]),
                          examples_at_most_nine=entry["examples"]))
    return dict(source_graph6=source["graph6"], centre=centre,
                labelled_variants=sum(x["labelled_variants"] for x in cases),
                addition_only_variants=sum(x["addition_only_variants"] for x in cases),
                spectrum_matches=sum(counts.values()), distribution=distribution(counts),
                addition_only=distribution(ext), cuts=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    data = parser.add_mutually_exclusive_group(required=True)
    data.add_argument("--checker", type=Path)
    data.add_argument("--output", type=Path, help="read an existing checker transcript")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--save", action="store_true")
    args = parser.parse_args()
    source = json.loads(Path(__file__).with_name("m19_example.json").read_text())["nearby_degree_nine"]
    if args.checker:
        inputs = " ".join(map(str, [source["centre"], *source["adjacency_masks"]])) + "\n"
        output = subprocess.run([args.checker.resolve()], input=inputs, text=True,
                                stdout=subprocess.PIPE, check=True).stdout
    else:
        output = args.output.read_text()
    receipt = evaluate(output, source)
    path = Path(__file__).with_suffix(".json")
    if args.save:
        path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if args.check and receipt != json.loads(path.read_text(encoding="utf-8")):
        raise ValueError("rewiring receipt differs")
    print(json.dumps({k: v for k, v in receipt.items() if k != "cuts"}))
