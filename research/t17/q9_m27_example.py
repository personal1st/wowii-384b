"""Recount the 17 triangle labels and every deletion set of the M=27 example."""
import argparse
import json
from pathlib import Path

from m19_example import verify


def evaluate():
    rows = [65536, 49216, 88768, 65792, 1312, 66832, 48646, 43012, 83000,
            56388, 119664, 127684, 126532, 121024, 114438, 97986, 64813]
    return verify(rows, 12, 9, r"H~zV\x{", [10, 1068, 110], maximum_count=27)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    result = evaluate()
    if parser.parse_args().check:
        if result != json.loads(Path(__file__).with_suffix(".json").read_bytes()):
            raise ValueError("M=27 example differs from stored receipt")
    else:
        print(json.dumps(result, indent=2))
