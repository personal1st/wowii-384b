"""Build the witness tables for the M=17,18,19 Lean disjoint-union proof."""
import argparse
from itertools import combinations
from pathlib import Path

import networkx as nx

from sat_codegree_seeds import seeds


def witness(graph):
    n = len(graph)
    rows = [sum(1 << u for u in graph[v]) for v in range(n)]
    packed = sum(row << (n * v) for v, row in enumerate(rows))
    for kept_size in range(n + 1):
        for kept in combinations(range(n), kept_size):
            mask = sum(1 << v for v in kept)
            if all(mask >> v & 1 or (row & mask).bit_count() >= 2
                   for v, row in enumerate(rows)):
                return packed, ((1 << n) - 1) ^ mask, n - kept_size
    raise AssertionError("retaining all vertices always works")


def catalogue_data():
    cones = {17: [], 18: [], 19: []}
    for name in seeds():
        j = nx.from_graph6_bytes(name.encode())
        maximum = j.number_of_edges()
        if maximum not in cones or min(dict(j.degree()).values()) == 0:
            continue
        j.add_edges_from((v, 8) for v in range(8))
        lower = sorted(nx.triangles(j, v) for v in range(8))
        if all(x <= y for x, y in zip(lower, range(maximum-8, maximum))):
            cones[maximum].append(witness(j))
    exteriors = [witness(g) for g in nx.graph_atlas_g() if len(g) == 7]
    assert {m: len(rows) for m, rows in cones.items()} == {17: 786, 18: 485, 19: 249}
    assert len(exteriors) == 1044
    lines = ['module', '', 'namespace ConjectureLab.T17M19Base', '',
             '/-- Row-major adjacency bits, deleted-vertex mask, and deletion size. -/',
             'public abbrev Entry := Nat × Nat × Nat', '']
    for name, records in [('cones17', cones[17]), ('cones18', cones[18]),
                          ('cones', cones[19]), ('exteriors', exteriors)]:
        lines.append(f'public def {name} : List Entry := [')
        for start in range(0, len(records), 4):
            chunk = records[start:start + 4]
            cells = ', '.join(f'(0x{g:x}, 0x{m:x}, {k})' for g, m, k in chunk)
            lines.append('  ' + cells + (',' if start + len(chunk) < len(records) else ']'))
        lines.append('')
    lines.extend(['end ConjectureLab.T17M19Base', ''])
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    data = catalogue_data()
    target = Path(__file__).resolve().parents[2] / 'ConjectureLab' / 'T17M19BaseData.lean'
    if args.save:
        target.write_text(data, encoding='utf-8')
    elif data != target.read_text(encoding='utf-8'):
        raise ValueError('the generated table differs')
    print('786 + 485 + 249 cone witnesses and 1044 exterior witnesses')
