"""Replay the articulation-side census using connected graph6 files or geng."""
import argparse
import json
import subprocess
from collections import Counter
from pathlib import Path


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checker", type=Path)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--inputs", type=Path, help="directory with groupN.g6")
    source.add_argument("--geng", type=Path)
    p.add_argument("--max-order", type=int, default=9, choices=range(2, 11))
    p.add_argument("--check", action="store_true")
    p.add_argument("--save", action="store_true", help="save the census beside this script")
    args = p.parse_args()
    connected = [0, 1, 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571]
    audit = []
    signatures = {}
    # No high vertex of a hypothetical half of order 2 can have a
    # non-root high count >=2, even with one ear attached.
    for n in range(3, args.max_order + 1):
        if args.geng:
            data = subprocess.check_output([args.geng.resolve(), "-cq", str(n)])
        else:
            data = (args.inputs / f"group{n}.g6").read_bytes()
        if len(data.splitlines()) != connected[n]:
            raise ValueError(f"unexpected input size at order {n}")
        for kind in range(3):
            output = subprocess.check_output([args.checker.resolve(), str(kind)], input=data)
            rows = [tuple(map(int, line.split())) for line in output.splitlines()]
            signatures[n-1, kind] = rows
            audit.append(dict(order=n, ear=kind, connected=connected[n], signatures=len(rows)))
            print(n, kind, len(rows), flush=True)
    pairs = Counter()
    for (k, kind), left in signatures.items():
        if not kind or not left or (14-k, 0) not in signatures:
            continue
        for _, _, a, x, keep, *drop in left:
            for _, _, b, y, keep2, *drop2 in signatures[14-k, 0]:
                if a & b or (a|b) >> (x+y) & 1 or x+y<2 or x+y>38:
                    continue
                if keep + keep2 >= 9:
                    continue
                if any(1 + drop[j] + drop2[2-j] >= 9 for j in range(3)):
                    continue
                pairs[k,kind] += 1
    small = {str(k): signatures[k,1] for k in (4,5) if (k,1) in signatures}
    result = dict(half_census=audit, compatible_pairs={str(k):v for k,v in pairs.items()},
                  small_ordinary_sides=small)
    serialized = json.dumps(result, indent=2)+"\n"
    path = Path(__file__).with_suffix(".json")
    if args.check:
        if json.loads(serialized) != json.loads(path.read_text()):
            raise ValueError("separator census differs")
    elif args.save:
        path.write_text(serialized, encoding="utf-8")
    else:
        print(serialized)


if __name__ == "__main__":
    main()
