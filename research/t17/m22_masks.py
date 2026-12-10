"""Verify fixed-cone extensions on every seven-vertex unlabelled exterior."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

import networkx as nx


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--audit", action="store_true",
                        help="omit the minimum-cost bound and compare sampled deletion queries directly")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    prior = json.loads((here/"sat_m22.json").read_bytes())
    seeds = [seed for seed,row in prior.items() if row["status"]=="relaxation_survives"]
    if len(seeds)!=10: raise ValueError("expected the ten previously open seeds")
    seven = [nx.to_graph6_bytes(g,header=False).strip() for g in nx.graph_atlas_g() if len(g)==7]
    if len(seven)!=1044: raise ValueError("incomplete exterior atlas")
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        exterior = work/"exterior.g6"
        exterior.write_bytes(b"\n".join(seven)+b"\n")
        def run(item):
            i, seed=item
            path=work/f"{i}.g6"
            path.write_bytes((seed+"\n").encode("ascii"))
            options=["--audit"] if args.audit else []
            output=subprocess.check_output([args.checker.resolve(),path,exterior,*options],text=True).strip().split()
            if len(output)!=5+args.audit or output[0]!=seed: raise ValueError(output)
            all_graphs, entered, prefixes, survivors = map(int,output[1:5])
            if all_graphs!=len(seven) or entered!=prior[seed]["outside_graphs"]: raise ValueError(output)
            print(seed,all_graphs,entered,prefixes,survivors,flush=True)
            row=dict(exterior_classes=all_graphs,with_initial_mu_at_most_8=entered,
                     search_prefixes=prefixes,exteriors_with_candidate=survivors)
            if args.audit: row["direct_nine_comparisons"]=int(output[5])
            return seed,row
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            result=dict(executor.map(run,enumerate(seeds)))
    receipt = here/("m22_masks_audit.json" if args.audit else "m22_masks.json")
    if args.save:
        receipt.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    if args.check and result!=json.loads(receipt.read_bytes()): raise ValueError("receipt mismatch")


if __name__ == "__main__":
    main()
