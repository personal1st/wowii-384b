"""Check cone exteriors for bases of order 10 or 11 and read the order-11 geng stream."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def read_complement(code):
    if len(code) != 11 or code[0] != ord("J") or min(code) < 63 or max(code) > 126:
        raise ValueError(("graph6", code))
    bits = 0
    for ch in code[1:]:
        bits = (bits << 6) | (ch-63)
    if bits & 31:
        raise ValueError(("graph6 padding", code))
    rows = [0]*11
    for v in range(11):
        for u in range(v):
            if bits >> (59-v*(v-1)//2-u) & 1:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
    return rows


class Retained:
    def __init__(self, size, order=11):
        sets = [sum(1 << i for i in k) for k in combinations(range(order+1), size)]
        self.full = (1 << len(sets))-1
        self.hit = [sum(1 << i for i, k in enumerate(sets) if k >> v & 1) for v in range(order+1)]
        self.twice = [sum(1 << i for i, k in enumerate(sets) if (k & a).bit_count() >= 2)
                      for a in range(1 << order)]
        self.veto = []
        for a in range(1 << order):
            self.veto.append(sum(1 << i for i,k in enumerate(sets)
                                 if (a & k).bit_count() >= size-1))

    def supported(self, missing):
        good = self.full
        for u, absent in enumerate(missing):
            good &= self.hit[u] | ~self.veto[absent]
        return good


def clique_masks(compatible, candidates):
    yield 0
    while candidates:
        bit = candidates & -candidates
        candidates ^= bit
        for tail in clique_masks(compatible, candidates & compatible[bit.bit_length()-1]):
            yield bit | tail


def edge_count(j, a):
    return sum((j[v] & a).bit_count() for v in indices(a))//2


def screen(rows, keep_eight, keep_seven):
    """Test whether the cone admits eight or seven deletions with exterior help."""
    order = len(rows)
    outside = 15 - order
    allbase = (1 << order)-1
    j = [allbase ^ (1 << i) ^ row for i, row in enumerate(rows)]
    if 0 in j:
        return "unsupported_apex_edge"
    maximum = sum(row.bit_count() for row in j)//2
    base = sorted(row.bit_count() + edge_count(j, row) for row in j)
    if any(b > maximum-order+i for i, b in enumerate(base)):
        return "initial_counts"
    keep = keep_eight.supported(rows)
    if not keep:
        return "no_four" if order == 11 else "no_three"
    uncovered = sum(1 << i for i in range(order) if not keep & keep_eight.hit[i])
    # Any pair with seven common neighbours in the cone cannot be touched
    # simultaneously from outside. The centre is among the common neighbours.
    compat = [0]*order
    equip = [0]*order
    for u, v in combinations(range(order), 2):
        if (j[u] & j[v]).bit_count() >= 6:
            continue
        equip[u] |= 1 << v
        equip[v] |= 1 << u
        if not (keep & keep_eight.hit[u] & keep_eight.hit[v]):
            compat[u] |= 1 << v
            compat[v] |= 1 << u
    singles = [(edge_count(j, a), a) for a in clique_masks(compat, allbase)]
    singles = [(c,a) for c,a in singles if 0 < c < maximum]
    paired = []
    available = list(clique_masks(equip, uncovered))
    for a, b in combinations(available, 2):
        overlap = (a & b).bit_count()
        t, s = edge_count(j, a)+overlap, edge_count(j, b)+overlap
        if 0 < t < maximum and 0 < s < maximum and t != s:
            paired.append((t, s, a, b))
    possible = {t for t, _ in singles} | {c for t,s,_,_ in paired for c in (t,s)}
    if len(possible) < outside:
        return "four_labels" if order == 11 else "five_labels"
    # After seven deletions in the cone, no two
    # exterior components may both supply a deletion to the same retained set.
    seven_deleted = keep_seven.supported(rows)
    groups = [[(1 << t, seven_deleted & keep_seven.twice[a]) for t, a in singles], []]
    for t,s,a,b in paired:
        if keep_seven.twice[a] & keep_seven.twice[b] & seven_deleted:
            continue
        hit = 0
        for u in indices(a | b):
            hit |= keep_seven.hit[u]
        groups[1].append(((1 << t) | (1 << s), hit & seven_deleted))
    groups = [sorted(set(g)) for g in groups]

    def choose(k, edges, labels, hits, first):
        if k == 0:
            return True
        group = groups[bool(edges)]
        for index in range(first, len(group)):
            label, hit = group[index]
            if labels & label or hits & hit:
                continue
            if choose(k-1, max(edges-1,0), labels|label, hits|hit, 0 if edges==1 else index+1):
                return True
        return False

    if any(choose(outside-r,r,0,0,0) for r in range(outside//2+1)):
        return "residual"
    return "five_retained" if order == 11 else "four_retained"


def census(geng):
    run = subprocess.run([str(geng.resolve()), "-d3", "11", "20:24"], capture_output=True,
                         check=True)
    three, four, five = Retained(3), Retained(4), Retained(5)
    keys = ["graphs", "apex_in_triple", "triple_without_apex", "eight_common", "passed"]
    report = {}
    for line in run.stderr.decode().splitlines():
        if line.startswith("q11 "):
            edges, *values = map(int, line.split()[1:])
            if len(values) != len(keys) or values[0] != sum(values[1:]):
                raise ValueError(("stage-one totals", line))
            report[55-edges] = dict(geng=dict(zip(keys, values)), exterior=Counter(),
                                     five_retained_codes=[])
    if set(report) != set(range(31,36)):
        raise ValueError("geng did not supply all five plugin totals")
    by_maximum = {m: set() for m in report}
    for code in run.stdout.splitlines():
        f = read_complement(code)
        maximum = 55 - sum(row.bit_count() for row in f)//2
        if code in by_maximum[maximum] or min(r.bit_count() for r in f) < 3:
            raise ValueError(("invalid residual graph", code))
        by_maximum[maximum].add(code)
        if three.supported(f):
            raise ValueError(("unexpected retained triple", code))
        if any((a | b | (1 << u) | (1 << v)).bit_count() <= 4
               for (u,a),(v,b) in combinations(enumerate(f),2)):
            raise ValueError(("unexpected saturated pair", code))
        reason = screen(f, four, five)
        if reason in {"residual", "no_four"}:
            raise ValueError((maximum, code, reason))
        report[maximum]["exterior"][reason] += 1
        if reason == "five_retained":
            report[maximum]["five_retained_codes"].append(code.decode())
    for m, r in report.items():
        if sum(r["exterior"].values()) != r["geng"]["passed"]:
            raise ValueError(("geng stream differs from reported count", m))
        r["five_retained_codes"].sort()
        r["residual_graph6_sha256"] = sha256(
            b"".join(code+b"\n" for code in sorted(by_maximum[m]))).hexdigest()
        print(m, r["geng"], dict(r["exterior"]))
    return {str(m):report[m] for m in sorted(report, reverse=True)}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--geng", type=Path, required=True, help="geng compiled with q11_census.h")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = census(args.geng)
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and report != json.loads(receipt.read_bytes()):
        raise ValueError("stored census differs")


if __name__ == "__main__":
    main()
