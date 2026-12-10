"""Verify five explicit eleven-degree maxima and count every removable subset."""
import argparse
import json
from pathlib import Path

from m19_example import verify


# Each integer is a neighbour mask on the common vertex set 0,...,16.
ROWS = {
    31: [65536,18432,36992,66816,66336,67088,61440,59396,111640,123952,
         129832,128130,126276,122816,114370,98244,65337],
    32: [65536,18432,36992,66816,66336,67088,61440,59396,130072,111664,
         129832,128386,61252,122816,114114,98244,61241],
    33: [65536,18432,36992,66816,66336,67088,61440,59396,130072,130096,
         111400,127874,126788,122816,113602,98244,65337],
    34: [65536,18432,38016,66816,66336,67344,61440,59396,130104,130096,
         111404,127874,126788,122816,113602,98244,65337],
    35: [65536,18432,36992,66816,66336,67088,61824,59460,130136,130096,
         111400,127874,126788,122816,113602,98244,65337],
}
WITNESSES = {
    31: ("JO?XMl~Zw~_", [9, 497, 0]),
    32: ("JO?Xm|~\\w|_", [9, 499, 0]),
    33: ("JO?Xu|~]w~_", [9, 502, 0]),
    34: ("JOAXu|~]w~_", [10, 902, 67]),
    35: ("JY?Xu|~]w~_", [10, 895, 89]),
}


def evaluate():
    result = {}
    for maximum, rows in ROWS.items():
        code, expected = WITNESSES[maximum]
        case = verify(rows, 15, 11, code, expected, maximum_count=maximum)
        case["edges"] = sum(row.bit_count() for row in rows)//2
        result[str(maximum)] = case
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
        receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    if args.check and result != json.loads(receipt.read_bytes()):
        raise ValueError("eleven-degree example receipt differs")
    for m, case in result.items():
        print(m, case["edges"], case["full_graph"]["maximum"],
              case["full_graph"]["removable_by_size"][9:11])
