"""Eight-vertex partial domination with distinct degree-plus-triangle labels."""
import argparse
import json
from itertools import combinations
from math import factorial
from pathlib import Path

import networkx as nx

from q10_dense import canonical


def components(rows):
    unseen = (1 << len(rows)) - 1
    parts = []
    while unseen:
        part = unseen & -unseen
        live = part
        while live:
            bit = live & -live
            live -= bit
            extra = rows[bit.bit_length()-1] & ~part
            live |= extra
            part |= extra
        parts.append(part)
        unseen &= ~part
    return parts


def run():
    n = 8
    full = (1 << n) - 1
    pairs = tuple(combinations(range(n), 2))
    atlas = {}
    for graph in nx.graph_atlas_g():
        if len(graph) != 7:
            continue
        rows = [sum(1 << j for j in graph[i]) for i in range(7)]
        key, aut = canonical(rows)
        if key in atlas:
            raise ValueError("duplicate parent")
        atlas[key] = (rows, factorial(7)//aut)
    mass = sum(size for rows, size in atlas.values())
    if mass != 1 << 21:
        raise ValueError("incomplete parents")
    total = automatic = eligible = bad = 0
    examples = []
    for rows, _ in atlas.values():
        for mask in range(128):
            graph = [row | ((mask >> i & 1) << 7) for i, row in enumerate(rows)] + [mask]
            total += 1
            targets = sum(1 << i for i, row in enumerate(graph) if row.bit_count() >= 2)
            closed = [r | (1 << i) for i, r in enumerate(graph)]
            covers = [closed[i] | closed[j] for i, j in pairs]
            if any(targets & ~c == 0 for c in covers):
                automatic += 1
                continue
            labels = []
            for v, row in enumerate(graph):
                triangles_twice = sum((row & other).bit_count() for j, other in enumerate(graph)
                                      if row >> j & 1)
                labels.append(row.bit_count() + triangles_twice // 2)
            parts = components(graph)
            t = targets
            while t:
                if (all(part & ~t for part in parts)
                    and len({label for j, label in enumerate(labels) if t >> j & 1}) == t.bit_count()):
                    eligible += 1
                    if all(t & ~c for c in covers):
                        bad += 1
                        examples.append((graph,t))
                t = (t-1) & targets
    return {'parents': len(atlas), 'labelled_parent_mass': mass, 'extensions': total,
            'two_points_dominate_all_degree_ge_two': automatic,
            'admissible_nonempty_target_sets_in_remaining': eligible,
            'undominated': bad, 'examples': examples}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run()
    path = Path(__file__).with_suffix('.json')
    if args.save:
        path.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8', newline='\n')
    if args.check and result != json.loads(path.read_bytes()):
        raise ValueError("receipt differs")
    print({key: value for key, value in result.items() if key != 'examples'})
    if result['examples']:
        print(result['examples'][0])
