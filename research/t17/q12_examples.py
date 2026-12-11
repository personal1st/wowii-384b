"""Check sharp examples and examples whose positive component retains degree twelve."""
from itertools import combinations

import networkx as nx

from m21_example import enumerate_deletions
from q11_examples import ROWS


# Toggle these edges in the earlier M=31 example. All twelve edges incident
# with its new maximum are then in triangles, so the cone survives reduction.
EDITS = {
    31: [(1, 11), (1, 15), (9, 14)],
    32: [(1, 3), (1, 11), (1, 15)],
    33: [(1, 2), (3, 8), (3, 15)],
    34: [(1, 2), (1, 3), (5, 15)],
    35: [(1, 2), (3, 13), (3, 15)],
}


def check(rows, changes, maximum, positive_degree):
    graph = nx.Graph()
    graph.add_nodes_from(range(17))
    graph.add_edges_from((u, v) for u, v in combinations(graph, 2) if rows[u] >> v & 1)
    for u, v in changes:
        if graph.has_edge(u, v):
            graph.remove_edge(u, v)
        else:
            graph.add_edge(u, v)
    counts = nx.triangles(graph)
    degree_in_triangles = sum(bool(set(graph[u]) & set(graph[15])) for u in graph[15])
    if not (nx.is_connected(graph) and len(set(counts.values())) == 17 and
            counts[15] == max(counts.values()) == maximum and graph.degree(15) == 12 and
            degree_in_triangles == positive_degree):
        raise ValueError(('example outside its branch', maximum, changes))
    result = enumerate_deletions(graph)
    return (result['maximum'], *result['removable_by_size'][9:11])


if __name__ == '__main__':
    leaf_expected = [(9, 497, 0), (9, 499, 0), (9, 502, 0), (10, 902, 67), (10, 895, 89)]
    core_expected = [(10, 669, 54), (10, 1567, 234), (11, 1385, 218),
                     (11, 2596, 511), (11, 2157, 400)]
    for m in range(31, 36):
        leaf = check(ROWS[m], [(0, 16), (0, 15)], m, 11)
        core = check(ROWS[31], EDITS[m], m, 12)
        if (leaf, core) != (leaf_expected[m-31], core_expected[m-31]):
            raise ValueError(('unexpected deletion counts', m, leaf, core))
        print(f'M={m}: (maximum deletable, nine-sets, ten-sets) '
              f'with leaf moved {leaf}, with all twelve neighbours in triangles {core}')
