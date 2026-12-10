"""Unpack the pinned catalogue into per-order inputs for run.py, using only Python."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE.parents[1] / ".lake/t15")
    out = parser.parse_args().out
    census = json.loads((HERE / "neighbour_census.json").read_bytes())
    data = gzip.decompress((HERE / "cones.g6.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != census["sha256"]:
        raise ValueError("catalogue SHA-256 mismatch")
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out) as temp:
        stage = Path(temp)
        offset = 0
        for q in range(6, 15):
            count = census["by_order"][str(q)]
            width = 2 + (q * (q-1)//2 + 5)//6  # size byte, edge bits, newline
            end = offset + width * count
            block = data[offset:end]
            if (len(block) != width*count or block[::width] != bytes([q+63])*count
                    or block[width-1::width] != b"\n"*count):
                raise ValueError(f"order {q} is missing, truncated or mislabeled")
            (stage / f"neighbours-{q}.g6").write_bytes(block)
            offset = end
        if offset != len(data):
            raise ValueError("extra data after order fourteen")
        (stage / "cones.g6").write_bytes(data)
        for path in stage.iterdir():
            target = out / path.name
            if not target.exists() or target.read_bytes() != path.read_bytes():
                path.replace(target)
    print(f"{census['candidates']:,} inputs in {out.resolve()}")


if __name__ == "__main__":
    main()
