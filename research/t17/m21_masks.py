"""Run the complete cross-edge search for maximum-20 or maximum-21 degree-eight cones."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

import networkx as nx

from sat_codegree_seeds import seeds


def neighbourhoods(maximum=21):
    accepted = []
    for code in seeds():
        j = nx.from_graph6_bytes(code.encode())
        if j.number_of_edges()!=maximum:
            continue
        base = sorted(j.degree(v)+nx.triangles(j,v) for v in j)
        if all(lower<=available for lower,available in zip(base,range(maximum-8,maximum))):
            accepted.append(code)
    if len(accepted)!={17:786,18:485,19:249,20:109,21:40}[maximum]:
        raise ValueError("unexpected number of initially admissible cones")
    return accepted


def removable_counts(rows):
    counts = [0]*(len(rows)+1)
    for deleted in range(1<<len(rows)):
        if all(not (deleted>>v&1) or (row&~deleted).bit_count()>=2
               for v,row in enumerate(rows)):
            counts[deleted.bit_count()]+=1
    return counts


def verify_candidate(line, code, maximum=21):
    marker,*raw = line.split()
    rows = list(map(int,raw))
    if marker!="candidate" or len(rows)!=16:
        raise RuntimeError(line)
    g=nx.Graph()
    g.add_nodes_from(range(16))
    g.add_edges_from((a,b) for a,b in combinations(range(16),2) if rows[a]>>b&1)
    if rows!=[sum(1<<u for u in g[v]) for v in g]:
        raise ValueError("the positive extension is not a simple graph")
    labels=list(nx.triangles(g).values())
    actual_seed=nx.to_graph6_bytes(g.subgraph(range(8)),header=False).decode().strip()
    if (rows[8]!=255 or actual_seed!=code or len(set(labels))!=16
            or min(labels)<1 or max(labels)!=maximum):
        raise ValueError("candidate failed a fixed-cone or triangle condition")
    positive=removable_counts(rows)
    if any(positive[9:]):
        raise ValueError("reported extension actually has a nine-point deletion")
    final=[]
    if nx.is_connected(g):
        for root in range(16):
            leaf_rows=rows.copy()
            leaf_rows[root]|=1<<16
            leaf_rows.append(1<<root)
            counts=removable_counts(leaf_rows)
            final.append(dict(root=root,removable_by_size=counts,
                              counterexample=max(i for i,c in enumerate(counts) if c)<=8))
    return dict(adjacency=rows, positive_counts=labels, removable_by_size=positive, leaves=final)


def check_joint_bounds(maximum, exterior):
    labels=set(range(1,maximum))
    ceiling=sum(range(maximum-8,maximum))
    for group in combinations(range(1,maximum),7):
        loss=sum(max(0,value-(maximum-9)+index) for index,value in enumerate(reversed(group)))
        if ceiling-loss!=sum(sorted(labels.difference(group))[-8:]):
            raise ValueError("joint label bound disagrees with the eight largest available labels")
    for graph in exterior:
        edges={frozenset(edge) for edge in graph.edges()}
        for a,b in combinations(graph,2):
            if set(graph[a])-{b}!=set(graph[b])-{a}:
                continue
            swap={a:b,b:a}
            moved={frozenset(swap.get(v,v) for v in edge) for edge in edges}
            if edges!=moved:
                raise ValueError("neighbour comparison did not give a transposition automorphism")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker",type=Path)
    parser.add_argument("--maximum",type=int,choices=(20,21),default=21)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("jobs must be positive")
    js=neighbourhoods(args.maximum)
    exterior_graphs=[g for g in nx.graph_atlas_g() if len(g)==7]
    if args.maximum==20:
        check_joint_bounds(args.maximum,exterior_graphs)
    seven=[nx.to_graph6_bytes(g,header=False).strip() for g in exterior_graphs]
    if len(seven)!=1044:
        raise ValueError("expected the full seven-vertex graph atlas")
    checker=args.checker.resolve()
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        exterior=work/"exterior.g6"
        exterior.write_bytes(b"\n".join(seven)+b"\n")
        def check_seed(item):
            i,code=item
            seed=work/f"seed{i}.g6"
            seed.write_bytes((code+"\n").encode("ascii"))
            cli=[checker,seed,exterior]
            if args.audit:
                cli.append("--audit")
            elif args.maximum==20:
                cli.append("--joint")
            p=subprocess.run(cli,check=True,capture_output=True,text=True)
            fields=p.stdout.strip().split()
            if len(fields)!=5+int(args.audit) or fields[0]!=code:
                raise RuntimeError(p.stdout)
            total,entered,prefixes,survivors=map(int,fields[1:5])
            if total!=len(seven):
                raise ValueError("checker did not finish the exterior list")
            row=dict(exterior_classes=total,with_initial_mu_at_most_8=entered,
                     search_prefixes=prefixes,exteriors_with_candidate=survivors)
            if args.audit:
                row["direct_nine_comparisons"]=int(fields[5])
            if p.stderr or survivors:
                rows=[verify_candidate(line,code,args.maximum) for line in p.stderr.splitlines()]
                if survivors<1 or len(rows)<survivors:
                    raise ValueError("unexpected candidate count")
                row["candidate_extensions"]=rows
            print(i+1,code,entered,prefixes,survivors,flush=True)
            return code,row
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            result=dict(pool.map(check_seed,enumerate(js)))
    suffix="_audit" if args.audit else ""
    receipt=Path(__file__).with_name(f"m{args.maximum}_masks{suffix}.json")
    if args.save:
        receipt.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    if args.check and json.loads(receipt.read_bytes())!=result:
        raise ValueError("saved and computed receipts differ")


if __name__=="__main__":
    main()
