"""Replay the single-row extension sieve over all ten outstanding M=22 cones."""
import argparse
import json
from pathlib import Path
import subprocess
import networkx as nx
from sat_m22 import removable_number


def run(checker):
    here = Path(__file__).parent
    prior = json.loads((here/"sat_m22.json").read_text())
    exterior = [(nx.to_graph6_bytes(g,header=False).decode().strip(),removable_number(g))
                for g in nx.graph_atlas_g() if len(g)==7]
    inputs = [(code,graph) for code,data in prior.items()
              if data["status"]=="relaxation_survives" for graph,mu in exterior
              if mu+data["rank"]<=8]
    output = subprocess.run([checker],input="".join(f"{c} {w}\n" for c,w in inputs),
                            capture_output=True,text=True,check=True).stdout.splitlines()
    rows = [line.split() for line in output]
    if [(c,w) for c,w,_,_ in rows] != inputs:
        raise ValueError("output catalogue differs")
    stats = {}
    for c,w,possible,nodes in rows:
        s = stats.setdefault(c,dict(exteriors=0,nodes=0,survivors=0))
        s["exteriors"] += 1
        s["nodes"] += int(nodes)
        s["survivors"] += int(possible)
    return dict(pairs=len(inputs),rows=stats)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checker")
    p.add_argument("--check",action="store_true")
    p.add_argument("--save",action="store_true")
    args = p.parse_args()
    data = run(args.checker)
    path = Path(__file__).with_suffix(".json")
    if args.check and data!=json.loads(path.read_text()):
        raise ValueError("single-row extension receipt differs")
    if args.save:
        path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(data)
