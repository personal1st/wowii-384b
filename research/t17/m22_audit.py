"""Replay the partial-cross-neighbourhood bound on the ten remaining cones."""
from collections import Counter
import json
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys

import networkx as nx


def deletable(g,k):
    return any(all(len(set(g[v])-set(s))>=2 for v in s)
               for s in combinations(g,k))


def audit(binary):
    old=json.loads(Path(__file__).with_name("sat_m22.json").read_text())
    graphs=[g for g in nx.graph_atlas_g() if len(g)==7]
    groups={k:[nx.to_graph6_bytes(g,header=False).decode().strip() for g in graphs if not deletable(g,k)]
            for k in (2,3)}
    jobs=[(code,w) for code,item in old.items() if item["status"]=="relaxation_survives"
          for w in groups[9-item["rank"]]]
    out=run([binary],input="".join(f"{code} {w}\n" for code,w in jobs),text=True,
            capture_output=True,check=True).stdout.splitlines()
    assert len(out)==len(jobs)
    counts={}
    unresolved={}
    node_counts={}
    for (code,w),line in zip(jobs,out):
        j,g,status,nodes=line.split()
        assert (j,g)==(code,w)
        counts.setdefault(j,Counter())[status]+=1
        node_counts.setdefault(j,[]).append(int(nodes))
        if status=="2":
            unresolved.setdefault(j,[]).append(g)
    visited={j:sum(values) for j,values in node_counts.items()}
    root_only={j:sum(x==1 for x in values) for j,values in node_counts.items()}
    return dict(counts=counts,root_only=root_only,visited=visited,unresolved=unresolved)


if __name__=="__main__":
    ret=audit(sys.argv[1])
    if "--check" in sys.argv:
        assert ret==json.loads(Path(__file__).with_suffix(".json").read_text())
    elif "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_text(json.dumps(ret,indent=2)+"\n")
    print(ret["counts"])
