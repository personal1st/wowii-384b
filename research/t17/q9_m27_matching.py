"""Audit the four matching exteriors for every eligible degree-nine M=27 cone.

Read only the graph6 keys from the main receipt. Reconstruct the labels, the
retained sets, and the qualifying components independently of its conclusions.
"""
import json
from pathlib import Path

from q9_m28_matching import cone_data, matching_survivors
from q9_m29_audit import demand


def audit(codes):
    eligible = [code for code in codes if cone_data(code, 27)[-1]]
    demand((len(codes), len(eligible)) == (369, 342), "unexpected catalogue sizes")
    exceptions = {}
    for code in eligible:
        triples = matching_survivors(code, maximum=27, use_quads=False)
        if any(triples):
            exceptions[code] = triples
            quads = matching_survivors(code, maximum=27)
            demand(not any(quads), (code, "matching case surviving quadruple constraints", quads))
    classes = [sum(v[r] > 0 for v in exceptions.values()) for r in range(4)]
    pins = [sum(v[r] for v in exceptions.values()) for r in range(4)]
    demand((len(exceptions), classes, pins) == (35, [19, 35, 19, 0], [19, 443, 39, 0]),
           "unexpected pair/triple survivors")
    print(f"{len(eligible)} eligible neighbourhoods among {len(codes)} classes")
    print(f"pairs/triples: {len(exceptions)} neighbourhoods, {classes} by matching size")
    print(f"surviving multisets of designated base edges by matching size: {pins}")
    print(f"pairs/triples/quadruples: all {len(eligible)*4} matching cases excluded")


if __name__ == "__main__":
    codes = json.loads(Path(__file__).with_name("q9_m27.json").read_bytes())["neighbourhoods"]
    audit(codes)
