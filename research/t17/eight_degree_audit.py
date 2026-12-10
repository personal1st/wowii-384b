"""Reconcile the two complete searches with the independent catalogue, cone by cone."""
import argparse
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def check(maximum):
    def read(name):
        return json.loads((ROOT / f"m{maximum}_{name}.json").read_bytes())

    catalogue = read("incidence")
    first = read("masks")
    second = read("seven")
    reference = catalogue["by_seed"]
    summary = catalogue["summary"]
    j_count, w_count = len(reference), summary["exterior_classes"]
    assert j_count == {17: 786, 18: 485, 19: 249}[maximum]
    assert w_count == 1044
    assert first.keys() == second["rows"].keys() == reference.keys()
    pairs = first_nodes = second_nodes = 0
    for name, cone in reference.items():
        a, b = first[name], second["rows"][name]
        assert a["exterior_classes"] == w_count
        assert a["with_initial_mu_at_most_8"] == b["exteriors"] == cone["outside_cases"]
        assert b["cone_removable"] == cone["cone_rank"]
        assert a["exteriors_with_candidate"] == 0 and not b["candidates"]
        assert not a.get("candidate_extensions")
        assert a["search_prefixes"] >= 0 and b["nodes"] >= 0
        pairs += cone["outside_cases"]
        first_nodes += a["search_prefixes"]
        second_nodes += b["nodes"]
    assert second["surviving_pairs"] == 0 and second["search_nodes"] == second_nodes
    assert pairs == second["checked_pairs"] == summary["checked_pairs"]
    assert j_count * w_count == pairs + summary["initially_witnessed_pairs"]
    return dict(maximum=maximum, cones=j_count, pairs=j_count * w_count,
                fixed=summary["initially_witnessed_pairs"], searched=pairs,
                first_nodes=first_nodes, second_nodes=second_nodes, candidates=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maxima", type=int, choices=(17, 18, 19), nargs="*")
    for m in parser.parse_args().maxima or (17, 18, 19):
        print(check(m))
