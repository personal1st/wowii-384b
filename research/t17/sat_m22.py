"""Bounded screening of degree-eight cones at maximum triangle count 22."""

from itertools import combinations
import json
from pathlib import Path
import sys

import networkx as nx

from sat_codegree_seeds import seeds
from sat_m23 import assignments


def removable_number(g):
    for size in range(len(g)-2, -1, -1):
        for vertices in combinations(g,size):
            if all(len(set(g[v])-set(vertices))>=2 for v in vertices):
                return size
    return 0


def main():
    exterior = []
    for w in nx.graph_atlas_g():
        if len(w)==7:
            triangles=sum(nx.triangles(w).values())//3
            exterior.append((removable_number(w),triangles,w.number_of_edges(),w))
    exterior.sort(key=lambda record:record[1:3],reverse=True)
    result={}
    for code in seeds():
        j = nx.from_graph6_bytes(code.encode())
        if j.number_of_edges()!=22:
            continue
        cone=j.copy()
        cone.add_edges_from((8,i) for i in range(8))
        base=[nx.triangles(cone,i) for i in range(8)]
        last=0
        for value in sorted(base):
            last=max(last+1,value)
        if last>=22:
            continue
        rank=removable_number(cone)
        budget=sum(range(14,22))-sum(base)
        max_size={}
        for mask in range(256):
            e=sum(((mask >> a) & (mask >> b) & 1) for a,b in j.edges)
            max_size[e]=max(max_size.get(e,0),mask.bit_count())
        limit=5_000_000
        checks=0
        def check_limit():
            nonlocal checks
            checks+=1
            if checks>limit:
                raise TimeoutError
        todo=[w for r,t,m,w in exterior if rank+r<=8]
        status="excluded"
        example=None
        examined=0
        try:
            for w in todo:
                examined+=1
                found=next(assignments(w,max_size,budget,check_limit),None)
                if found is not None:
                    status="relaxation_survives"
                    charge,edges,overlap,labels=found
                    example={"outside_graph6":nx.to_graph6_bytes(w,header=False).decode().strip(),
                             "one_outside_triangles":charge,"outside_edges":edges,
                             "overlaps":overlap,"labels":labels}
                    break
        except TimeoutError:
            status="resource_limit"
        result[code]={"rank":rank,"budget":budget,"outside_graphs":len(todo),
                      "examined":examined,"steps":checks,"status":status,"example":example}
    assert len(result)==12
    return result


if __name__=="__main__":
    result=json.dumps(main(),indent=2)
    if sys.argv[1:]==["--check"]:
        assert json.loads(result)==json.loads(Path(__file__).with_suffix(".json").read_text())
        print("All twelve M=22 screening outcomes verified.")
    else:
        print(result)
