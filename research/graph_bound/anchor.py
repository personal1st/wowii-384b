"""Precolouring bounds and equality tests for anchor.md.

Labels: Q2 has cubic 0, centre 1 and tips 2,3.
Q3 has cubic 4 and up to three new vertices 5,6,7.
The ear is 11. New ends and representatives use 8,9,10,12 in that order.
Only positive information (edges guaranteed to exist) is used for colours.
"""
from collections import Counter
from itertools import combinations, permutations, product


def models(two, three, r):
    cubic = ({0} if two else set()) | ({4} if three else set())
    diamond = set(range(4)) if two else set()
    pool = sorted(diamond - {0}) + [5, 6, 7]
    for triple in combinations(pool, 3) if three else [()]:
        new = set(triple) - diamond
        if new != set(range(5, 5 + len(new))) or {2, 3} <= set(triple):
            continue
        blocks = diamond | set(triple) | cubic
        extra = [8, 9, 10, 12]
        for labels in permutations(sorted(blocks | set(extra)), 2 + r):
            a, b, *reps = labels
            fresh = [x for x in labels if x not in blocks]
            if a in cubic or b in cubic or fresh != extra[:len(fresh)]:
                continue
            adj = {v: set() for v in blocks | set(labels) | {11}}
            cliques = [(a, b, u) for u in (*reps, 11)]
            if two:
                cliques.extend([(0, 1, 2), (0, 1, 3)])
            if three:
                cliques.append((4, *triple))
            for clique in cliques:
                for v in clique:
                    adj[v] |= set(clique) - {v}
            if any(len(adj[v]) != 3 for v in cubic) or (two and 3 in adj[2]):
                continue
            forced = (adj[a] & adj[b]) - {11}
            yield (two, triple, a, b, set(reps)), blocks, cubic, forced


def colours(spec):
    two, triple, a, b, reps = spec
    diamond = [(set(), set())]
    if two:
        diamond.extend([({0, 1}, {2, 3}), ({2, 3}, {0, 1})])
    clique = [(set(), set())]
    if triple:
        q = {4, *triple}
        clique.extend((set(t), q - set(t)) for t in combinations(q, 2))
    base = [({a, b}, {11, u}) for u in reps]
    for parts in product(base, diamond, clique):
        red, blue = [set.union(*sides) for sides in zip(*parts)]
        if not red & blue:
            yield red, blue
            yield red, blue | (reps - red)


def loss(paint, neighbours):
    bound = 0
    for red, blue in paint:
        if min(len(red & neighbours), len(blue & neighbours)) >= 2:
            return 99
        bound = max(bound, min(len(s - neighbours) for s, t in
                               [(red, blue), (blue, red)] if len(t & neighbours) <= 1))
    return bound


def cases(spec, blocks, cubic, g, exact, checks):
    two, triple, a, b, reps = spec
    paint = list(colours(spec))
    pool = sorted((blocks | {a, b} | reps) - cubic)
    row = Counter()
    for j in range(len(pool) + 1):
        for nb in combinations(pool, j):
            n = set(nb)
            kind = 'O' if not {a, b} <= n else 'M' if not n & reps else 'D'
            if kind == 'D' and len(n & reps) != 1:
                continue
            ell = loss(paint, n)
            row[kind] = min(ell, row.get(kind, 99))
            if kind == 'O' and not reps & blocks and ell == 2:
                if g == 8 and len(reps) == 1:
                    assert two and len(set(triple) & {2, 3}) == 1
                    assert not {a, b} & blocks and len(n & {a, b}) == 1
                    assert n == {2, 3} | reps | (n & {a, b})
                    sees = {frozenset(t & n) for r, s in paint
                            if len(r | s) == 11 for t in (r, s) if len(t & n) == 1}
                    assert sees == {frozenset(reps), frozenset(n & {a, b})}
                    checks['E8'] += 1
                if g == 7 and len(reps) == 2 and exact:
                    assert len({a, b} & set(triple)) == 1
                    forbidden = cubic | set.union(*(blue for _, blue in paint))
                    assert len(blocks - {a, b} - forbidden) <= 1
                    checks['EE7'] += 1
            if g == 7 and kind == 'D' and len(reps) == 2 and ell == 1:
                assert len((n & blocks) - {a, b} - reps) <= 1
                checks['D7'] += 1
            if g == 6 and kind == 'D' and len(reps) == 2 and ell == 0:
                # Equality at k=10 or 11. Both ends are in Q3, meeting Q2 at a tip.
                assert two and {a, b} <= set(triple)
                assert len({a, b} & {2, 3}) == 1
                assert set(triple) & {1, 2, 3} == {a, b} & {2, 3}
                checks['D6'] += 1
    return row


def compute():
    rows = {}
    checks = Counter()
    for types in product([False, True], repeat=2):
        for number in (1, 2):
            for spec, blocks, cubic, forced in models(*types, number):
                a, b, reps = spec[-3:]
                g = len(blocks | {a, b, 11}) - len(cubic)
                exact = reps == forced
                opts = cases(spec, blocks, cubic, g, exact, checks)
                checks['models', number] += 1

                def record(col, val):
                    rows[g, col] = min(rows.get((g, col), 99), val)

                if number == 1:
                    record('O', opts['O'])
                    more = spec[:-1] + (forced,)
                    others = opts if exact else cases(more, blocks, cubic, g, False, checks)
                    record('M', others.get('M', 99))
                    if not reps & blocks:
                        # One external choice. Further common neighbours allowed.
                        record('E', opts['O'])
                        record('ME', opts.get('M', 99))
                else:
                    record('D', opts.get('D', 99))
                    if not reps & blocks and exact:
                        record('EE', opts['O'])
    return rows, checks


def main():
    rows, checks = compute()
    print('g    O M D E EE ME')
    for g in range(3, 10):
        vals = [rows.get((g, c), 99) for c in ('O', 'M', 'D', 'E', 'EE', 'ME')]
        print(g, '  ', *('-' if v == 99 else v for v in vals))
        lo, lm, ld, le, lee, lme = vals
        for k in range(8, 15):
            threshold = 2*k - g + 1
            o = 3*(k-lo)//2
            m = (3*(k+1-lm)-4)//2
            d = (3*(k-ld)+1)//2
            e = 3*(k-le)//2
            ee = 3*(k-lee)//2
            if g == 6 and k in (10, 11):
                assert d == threshold
                d -= 1  # D6 equality excluded by the separate argument
            if k == 10 and g == 7:
                assert d == threshold and ee == threshold-2
                d -= 1   # D7
                ee -= 1  # EE7, conditional on needing the equality
            if k == 10 and g == 8:
                me = (3*(k+1-lme)-4)//2
                assert e == threshold-1 and m == threshold and me < threshold
                e -= 1   # E8
                m = max(me, e+1)  # with a single external M, skip it
            bounds = (o, m, d, e+1, ee+2)
            if max(bounds) >= threshold:
                assert k <= 9
                print('  unresolved k =', k, 'target', threshold,
                      'bounds incl. skipped points', bounds)
    print(checks)


if __name__ == '__main__':
    main()
