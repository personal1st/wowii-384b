"""Use maximum residual witnesses to restrict the two ends of every remaining ear."""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import networkx as nx


@lru_cache(None)
def graph_data(code):
    g=nx.from_graph6_bytes(code.encode())
    rows=[sum(1<<w for w in g[v]) for v in g]
    all_masks=range(1<<len(g))
    edges=[sum((row&m).bit_count() for v,row in enumerate(rows) if m>>v&1)//2 for m in all_masks]
    tau=[edges[row] for row in rows]
    good=[s for s in all_masks if all((row&~s).bit_count()>=2
                                     for v,row in enumerate(rows) if s>>v&1)]
    mu=max(s.bit_count() for s in good)
    return tau,edges,[s for s in good if s.bit_count()==mu],mu


def submasks(s):
    x=s
    while True:
        yield x
        if not x: break
        x=(x-1)&s


def pair_types(code, positive,twice):
    tau, edges, witnesses,mu=graph_data(code)
    fixed=set(t for v,t in enumerate(tau) if not positive>>v&1)
    marked=list(submasks(positive))
    types=set()
    for a in marked:
        for b in marked:
            # u can be a support of another ear edge or a leaf in the support graph.
            # v has no edge to another pair. Its triangle count is exact.
            vb=1+edges[b]+(a&b).bit_count()
            if vb<2 or vb in fixed: continue
            if any(b&~s and a&~s for s in witnesses): continue
            force_leaf=any(b &~s for s in witnesses)
            va=1+edges[a]+(a&b).bit_count()
            if force_leaf and (va<2 or va in fixed or va==vb): continue
            types.add((a,b,force_leaf,va,vb))
    return sorted(types)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("profiles",type=Path);ap.add_argument("ears",type=int)
    args=ap.parse_args()
    stats=Counter()
    survivors=[]
    for line in args.profiles.read_text().splitlines():
        if not line: continue
        code,p,t=line.split()
        positive,twice=int(p),int(t)
        tau,edges,wits,mu=graph_data(code)
        assert mu+args.ears==8
        types=pair_types(code,positive,twice)
        # Every pair contributes at least its leaf's exact, distinct value.
        # An isolated pair contributes both values exactly.
        states={(0,0,0)}
        only_one=positive^twice
        for _ in range(args.ears):
            nxt=set()
            for used,single,doubled in states:
                for a,b,isolated,va,vb in types:
                    values=1<<vb
                    if isolated: values|=1<<va
                    if values&used or ((single&(a|b))|(a&b)) & only_one: continue
                    nxt.add((used|values,single|a|b,doubled|(single&(a|b))|(a&b)))
            states=nxt
        ok=any(seen==positive and twice&~doubled==0 for _,seen,doubled in states)
        stats['profiles']+=1
        stats['surviving_profiles']+=ok
        if ok: survivors.append(line)
    print(json.dumps(stats))
    print(survivors[:5])


if __name__=="__main__": main()
