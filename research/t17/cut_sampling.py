"""Exact finite first-moment bounds with low vertices retained as witnesses."""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import comb
import json
from pathlib import Path


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def high_success(h, m, rank, triangles, low_neighbours):
    d = max(3 - low_neighbours, next(
        j for j in range(h) if choose(j, 2) >= rank - triangles))
    bad = sum(choose(h-m, left) * choose(m-1, d-left)
              for left in range(max(0, 2-low_neighbours)))
    return Fraction(m, h) * (1 - Fraction(bad, choose(h-1, d)))


def worst(h, m, ordinary_ends, double, pendant):
    ranks = ((1,) if h==16 else ()) + tuple(range(2,17))
    # One ordinary endpoint, a shared ordinary endpoint, or a pendant root.
    types = ((0, 0), (1, 1), (2, 2), (1, 2))
    scores = [[high_success(h, m, rank, tri, low) for tri, low in types]
              for rank in ranks]

    @lru_cache(None)
    def assign(i, single, shared, root):
        left = (h-i-single-shared-root, single, shared, root)
        if i==h:
            return Fraction(0)
        return min(scores[i][j] + assign(i+1, single-(j==1),
                                         shared-(j==2), root-(j==3))
                   for j in range(4) if left[j] > 0)

    ord_count = (ordinary_ends + 2*double)//2
    bonus = Fraction(ord_count * choose(h-m,2), choose(h,2))
    bonus += Fraction(pendant * (h-m), h)
    return assign(0, ordinary_ends, double, pendant) + bonus


def census():
    table=[]
    for h in (15,16):
        for e in range(9):
            for double, pendant in ((0,0),(1,0),(0,1)):
                ordinary=e-pendant
                single=2*ordinary-2*double
                if (h==16 and (double or pendant) or single<0 or
                    (double and ordinary<2) or single+double+pendant>h):
                    continue
                score, m=max((worst(h,m,single,double,pendant),m) for m in range(1,h+1))
                table.append(dict(high=h, ears=e, shared=double, pendant=pendant,
                                  sample=m, lower_bound=str(score), nine=score>8))
    return table


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args=p.parse_args()
    rows=census()
    path=Path(__file__).with_suffix(".json")
    if args.check:
        if json.loads(path.read_bytes())!=rows:
            raise SystemExit("receipt mismatch")
    else:
        path.write_bytes((json.dumps(rows,indent=2)+"\n").encode())
    for row in rows:
        if row["ears"] in (4,5,6): print(row)
