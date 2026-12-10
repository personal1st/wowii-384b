"""Verify concrete degree-eight examples at maximum triangle counts 17 and 18."""

import argparse
import json
from pathlib import Path

from m19_example import verify


EXAMPLES = {
    17: ([65536, 34816, 12416, 66848, 67072, 1800, 30720, 55300, 76840,
          123952, 68408, 62914, 125124, 88900, 113344, 88706, 63257],
         14, "GxeHvw", [9, 491, 0]),
    18: ([65536, 18432, 36992, 66816, 66336, 67088, 43136, 48452, 93336,
          89136, 123816, 62402, 27268, 56768, 48898, 93380, 34617],
         13, "Gl}SVk", [10, 535, 9]),
}


def evaluate():
    result = {}
    for maximum_count, (rows, centre, catalogue_code, expected) in EXAMPLES.items():
        record = verify(rows, centre, 8, catalogue_code, expected, maximum_count=maximum_count)
        record["maximum_triangle_count"] = maximum_count
        record["neighbourhood_catalogue_graph6"] = catalogue_code
        result[str(maximum_count)] = record
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = evaluate()
    receipt = Path(__file__).with_suffix(".json")
    if args.save:
        receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    if args.check and result != json.loads(receipt.read_text(encoding="utf-8")):
        raise ValueError("M=17 or M=18 example receipt differs")
    for maximum_count, record in result.items():
        counts = record["full_graph"]["removable_by_size"]
        print(f"M={maximum_count}: maximum={record['full_graph']['maximum']}, nine={counts[9]}, ten={counts[10]}")
