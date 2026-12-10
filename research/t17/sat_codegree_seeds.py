"""Enumerate all eight-vertex graphs up to isomorphism by removing isolates."""

import sys
from pathlib import Path

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graph_small"))
from extend import neighbourhoods


def seeds(order=8):
    if order == 7:
        graphs = [g for g in nx.graph_atlas_g() if len(g) == order]
        assert len(graphs) == 1044
        yield from (nx.to_graph6_bytes(g, header=False).decode("ascii").strip() for g in graphs)
        return
    if order != 8:
        raise ValueError("expected order seven or eight")
    graphs = [nx.empty_graph(8)]
    for base in neighbourhoods():
        graph = base.copy()
        graph.add_nodes_from(range(len(graph), 8))
        graphs.append(graph)
    assert len(graphs) == 12346
    for graph in graphs:
        yield nx.to_graph6_bytes(graph, header=False).decode("ascii").strip()


if __name__ == "__main__":
    order = int(sys.argv[2]) if len(sys.argv) == 3 else 8
    Path(sys.argv[1]).write_bytes(("\n".join(seeds(order)) + "\n").encode("ascii"))
