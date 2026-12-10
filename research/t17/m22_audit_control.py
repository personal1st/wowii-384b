"""Directly count all deletions of one real M=22, degree-eight example."""
from itertools import combinations
from pathlib import Path
import json
import sys
import networkx as nx


def evaluate():
    rows=[100734,22513,40945,2033,27023,33231,431,4478,255,7182,2574,1557,646,16400,8210,37,1]
    graph=nx.Graph()
    graph.add_nodes_from(range(17))
    graph.add_edges_from((v,u) for v,u in combinations(range(17),2) if rows[v]>>u&1)
    assert all(sum(1<<u for u in graph[v])==rows[v] for v in graph)
    assert nx.is_connected(graph) and graph.degree[8]==8 and rows[8]==255
    assert nx.to_graph6_bytes(graph.subgraph(range(8)),header=False).decode().strip()=="Gs~vj{"
    triangles=list(nx.triangles(graph).values())
    assert triangles[8]==max(triangles)==22 and len(set(triangles))==17
    counts=[0]*18
    nine=None
    for s in range(1<<17):
        if all(s>>v&1==0 or (row&~s).bit_count()>=2 for v,row in enumerate(rows)):
            counts[s.bit_count()]+=1
            if nine is None and s.bit_count()==9:
                nine=[v for v in graph if s>>v&1]
    outside=graph.subgraph(range(9,16))
    ranks=[len(s) for k in range(8) for s in combinations(outside,k)
           if all(len(set(outside[v])-set(s))>=2 for v in s)]
    assert counts[9:12]==[1514,297,19] and not any(counts[12:]) and max(ranks)==1
    return dict(cone_neighbourhood="Gs~vj{",graph6=nx.to_graph6_bytes(graph,header=False).decode().strip(),
                adjacency_masks=rows,triangles=triangles,centre=8,leaf=16,
                outside_removable_number=max(ranks),removable_by_size=counts,nine_witness=nine)


if __name__=="__main__":
    result=evaluate()
    path=Path(__file__).with_suffix(".json")
    if "--check" in sys.argv:
        assert result==json.loads(path.read_text())
    else:
        path.write_text(json.dumps(result,indent=2)+"\n")
    print(result)
