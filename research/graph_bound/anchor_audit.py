"""Direct finite audit of common-neighbour precolourings (unified_sample.md).

The ear is w, its ends a,b are not cubic, and x lies outside all the
displayed vertices. Q2 and Q3 are the closed neighbourhoods of the
cubic vertices with respectively two and three triangles.  Either block
may be absent.  Only edges forced by the blocks, the ear, and the chosen
common neighbours of a,b are inserted.  Extra unmodelled edges are not
needed for the precolourings.  g counts noncubic vertices of the union of
the two blocks and the ear triangle, before adding new representatives.

O: x misses at least one end; one representative.
M: x sees both ends and no common neighbour; use all forced ones.
D: x sees both ends and exactly one of two representatives.
E, EE: as in O with exactly one or two common neighbours, outside Q2,Q3.

For each local neighbour set N of x, the colourings fix a,b red and w
blue, choose at least one allowed common neighbour blue, and may fix
either or both cubic blocks. Q2 alternates on the 4-cycle, Q3 splits
two against two. A colouring with two neighbours of x on each side
rules out N. For each other colouring take the minimum size of side
minus N over sides whose opposite meets N in at most one vertex.
Maximise this minimum over the colourings, then minimise over N and the
allowed local configurations. A dash marks an empty family. This does
not assert existence of global extensions.
"""

from itertools import combinations, permutations, product


A, B, W, Z2, Z3 = range(5)
ENDS = {A, B}
EAR = ENDS | {W}
CASES = ("O", "M", "D", "E", "EE")
EXPECTED = {
    3: (1, 0, 0, 1, 1),
    4: (1, 0, 0, None, None),
    5: (1, 0, 0, 1, 1),
    6: (1, 0, 0, 1, 2),
    7: (1, 1, 1, 2, 2),
    8: (2, 1, 2, 2, 3),
    9: (3, 2, 3, 3, 4),
}


def edge(u, v):
    return (min(u, v), max(u, v))


def clique(vertices):
    return {edge(u, v) for u, v in combinations(vertices, 2)}


def identifications(length, prefix=(), first=5):
    # Cubic centres cannot be adjacent: the edge would put Z2 in the K4
    # on Z3 and force three triangles at Z2. Neither can be adjacent to W.
    # For each remaining slot reuse any old vertex, or introduce one fresh
    # label. A first-appearance labelling covers all identifications.
    if len(prefix) == length:
        yield prefix
        return
    for v in (A, B, *range(5, first+1)):
        if v in prefix[len(prefix)//3*3:]:
            continue
        yield from identifications(length, prefix+(v,), first+(v == first))


def blocks():
    for has_two, has_three in product((False, True), repeat=2):
        for slots in identifications(3*(has_two+has_three)):
            # The path in N(Z2) has a named middle; its ends are exchangeable.
            # The three neighbours of Z3 can be named in arbitrary order.
            if has_two and slots[1] > slots[2]:
                continue
            if has_three and sorted(slots[-3:]) != list(slots[-3:]):
                continue
            vertices = EAR | set(slots)
            g = len(vertices)
            edges = clique(EAR)
            absent = set()
            cubic = {}
            if has_two:
                m, l, r = slots[:3]
                cubic[Z2] = {m, l, r}
                edges.update({edge(Z2, v) for v in cubic[Z2]} | {edge(m, l), edge(m, r)})
                absent.add(edge(l, r))
            if has_three:
                cubic[Z3] = set(slots[-3:])
                edges.update(clique(cubic[Z3] | {Z3}))
            if edges & absent:
                continue
            yield g, vertices | cubic.keys(), edges, absent, cubic, slots


def check_block_coverage():
    """Independently put labelled triples on each possible union."""
    def key(two, three):
        def rename(slots):
            old = {A: A, B: B}
            return tuple(old.setdefault(v, len(old)+3) for v in slots)

        paths = (two, two[:1]+two[:0:-1]) if two else ((),)
        return bool(two), bool(three), min(rename(left+right)
            for left, right in product(paths, permutations(three)))

    expected = {key(s[:3] if Z2 in cubic else (), s[-3:] if Z3 in cubic else ())
                for _, _, _, _, cubic, s in blocks()}
    found = set()
    labelled = 0
    for g in range(3, 10):
        points = ENDS | set(range(5, g+2))
        paths = [()] + [(m, *pair) for m in points for pair in combinations(points-{m}, 2)]
        triples = [()] + list(combinations(points, 3))
        for path, triangle in product(paths, triples):
            if set(path+triangle) | ENDS != points:
                continue
            if path and (set(path[1:]) <= ENDS or set(path[1:]) <= set(triangle)):
                continue
            labelled += 1
            found.add(key(path, triangle))
    if found != expected or (labelled, len(found)) != (695, 79):
        raise ArithmeticError(("block coverage", labelled, len(found), found ^ expected))


def extensions(vertices, edges, absent, cubic, count):
    # The representatives may coincide with cubic centres if their three
    # prescribed neighbours already contain both ends of the ear.
    for old in range(count+1):
        for inside in combinations(sorted(vertices - EAR), old):
            reps = set(inside) | set(range(11, 11+count-old))
            required = edges | {edge(u, v) for u in reps for v in ENDS}
            if required & absent:
                continue
            if any(edge(z, v) in required and v not in neighbours
                   for z, neighbours in cubic.items() for v in ENDS):
                continue
            points = vertices | reps
            common = {u for u in points-EAR if all(edge(u, v) in required for v in ENDS)}
            yield points, reps, common


def subsets(points):
    for size in range(len(points)+1):
        yield from map(set, combinations(sorted(points), size))


def mark(points):
    return sum(1 << v for v in points)


def colourings(cubic, slots, allowed):
    options = [[(set(), set())], [(set(), set())]]
    if Z2 in cubic:
        m, l, r = slots[:3]
        options[0].extend([({Z2, m}, {l, r}), ({l, r}, {Z2, m})])
    if Z3 in cubic:
        q = cubic[Z3] | {Z3}
        options[1].extend((set(pair), q-set(pair)) for pair in combinations(sorted(q), 2))
    out = set()
    for active in subsets(allowed):
        if not active:
            continue
        for (red2, blue2), (red3, blue3) in product(*options):
            red = ENDS | red2 | red3
            blue = {W} | active | blue2 | blue3
            if red.isdisjoint(blue):
                out.add((mark(red), mark(blue)))
    if not out:
        raise ArithmeticError("missing base precolouring")
    return out


def loss(n, precolours):
    # The opposite side of any eligible side meets N in at most one vertex.
    # If neither side is eligible this neighbourhood has already been ruled out.
    answer = 0
    for red, blue in precolours:
        choices = [(side & ~n).bit_count() for side, other in ((red, blue), (blue, red))
                   if (other & n).bit_count() <= 1]
        if not choices:
            return None
        answer = max(answer, min(choices))
    return answer


def enumerate_table(strong_m=True, exact_external=True):
    bounds = {g: {case: None for case in CASES} for g in range(3, 10)}
    witnesses = {}
    for g, vertices, edges, absent, cubic, slots in blocks():
        for number in (1, 2):
            for points, reps, common in extensions(vertices, edges, absent, cubic, number):
                base = colourings(cubic, slots, reps)
                all_m = colourings(cubic, slots, common) if strong_m and number == 1 else base
                external = reps.isdisjoint(vertices) and (not exact_external or common == reps)
                for neighbours in subsets(points-{W}-cubic.keys()):
                    both = ENDS <= neighbours
                    if not both:
                        cases = (["O"] if number == 1 else [])
                        if external:
                            cases.append("E" if number == 1 else "EE")
                    elif number == 1 and neighbours.isdisjoint(common if strong_m else reps):
                        cases = ["M"]
                    elif number == 2 and len(neighbours & reps) == 1:
                        cases = ["D"]
                    else:
                        continue
                    if not cases:
                        continue
                    value = loss(mark(neighbours), all_m if cases == ["M"] else base)
                    if value is None:
                        continue
                    for case in cases:
                        prev = bounds[g][case]
                        if prev is None or value < prev:
                            bounds[g][case] = value
                            witnesses[g, case] = (slots, cubic, reps, neighbours)
    return bounds, witnesses


def main():
    check_block_coverage()
    table, _ = enumerate_table()
    actual = {g: tuple(row[k] for k in CASES) for g, row in table.items()}
    if actual != EXPECTED:
        raise ArithmeticError(("local bounds", actual))
    # Separate the two refinements from weaker versions of the same audit.
    loose, _ = enumerate_table(strong_m=False, exact_external=False)
    changes = {(g, c): loose[g][c] for g in table for c in CASES if table[g][c] != loose[g][c]}
    if changes != {(4, "E"): 1, (4, "EE"): 1, (6, "EE"): 1, (7, "M"): 0}:
        raise ArithmeticError(("weaker rules", changes))
    print("Checked 695 labelled block pairs, 79 up to relabelling.")
    print("g", *CASES)
    for size, row in table.items():
        print(size, *("-" if row[c] is None else row[c] for c in CASES))


if __name__ == "__main__":
    main()
