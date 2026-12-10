"""Search the degree-eight cones for maxima 17, 18 or 19 in resumable exterior shards."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

import networkx as nx
from m21_masks import neighbourhoods, verify_candidate


def run(checker, workers, shards, cache, mode, maximum=19, reverse_work=False, band=None):
    cones=neighbourhoods(maximum)
    sevens=[nx.to_graph6_bytes(g,header=False).strip()
            for g in nx.graph_atlas_g() if len(g)==7]
    if len(set(sevens))!=1044:
        raise ValueError("invalid exterior catalogue")
    columns=("exterior_classes","with_initial_mu_at_most_8","search_prefixes","exteriors_with_candidate")
    result={cone:dict.fromkeys(columns,0) for cone in cones}
    done=dict.fromkeys(cones,0)
    digest=sha256(checker.read_bytes()+mode.encode()+b"\n".join(sevens)+("\n".join(cones)).encode()).hexdigest()
    saved=None if cache is None else cache/f"{digest}-{shards}"
    if saved is not None:
        saved.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        for i,cone in enumerate(cones):
            (root/f"j{i}").write_bytes((cone+"\n").encode())
        for h in range(shards):
            (root/f"w{h}").write_bytes(b"\n".join(sevens[h::shards])+b"\n")

        def search(i,h):
            path=None if saved is None else saved/f"{i}-{h}.json"
            if path is not None and path.exists():
                return json.loads(path.read_bytes())
            output=subprocess.run([checker,root/f"j{i}",root/f"w{h}",mode],
                                  capture_output=True,text=True,check=True)
            code,*numbers=output.stdout.split()
            counts=list(map(int,numbers))
            if code!=cones[i] or len(counts)!=4 or counts[0]!=len(sevens[h::shards]):
                raise ValueError(f"incomplete shard {i} {h}: {output.stdout}")
            row=dict(zip(columns,counts))
            if output.stderr or counts[-1]:
                print(f"candidate reported at cone {i+1}, exterior shard {h}",flush=True)
                candidates=[verify_candidate(line,code,maximum) for line in output.stderr.splitlines()]
                if counts[-1]<1 or len(candidates)<counts[-1]:
                    raise ValueError("candidate total mismatch")
                row["candidate_extensions"]=candidates
            if path is not None:
                temporary=path.with_suffix(f".{os.getpid()}.tmp")
                temporary.write_text(json.dumps(row),encoding="utf-8")
                temporary.replace(path)
            return row

        # Alternate the two ends of the catalogue to put costly dense cones in flight early.
        order=sorted(range(len(cones)),key=lambda i:(min(i,len(cones)-1-i),-i))
        if reverse_work:
            order.reverse()
        if band:
            start,end=band
            if start<0 or start>=end or end>len(order):
                raise ValueError("invalid half-open work band")
            band_order=order[start:end]
            order=[band_order[i] for i in sorted(range(len(band_order)),
                   key=lambda i:(min(i,len(band_order)-1-i),i))]
        pool=ThreadPoolExecutor(max_workers=workers)
        try:
            todo={pool.submit(search,i,h):(i,h) for i in order for h in range(shards)}
            for future in as_completed(todo):
                i,h=todo[future]; code=cones[i]; row=future.result()
                if row[columns[0]]!=len(sevens[h::shards]):
                    raise ValueError("cached shard size mismatch")
                for key in columns:
                    result[code][key]+=row[key]
                if row.get("candidate_extensions"):
                    result[code].setdefault("candidate_extensions",[]).extend(row["candidate_extensions"])
                done[code]+=1
                if done[code]==shards:
                    print(i+1,code,*result[code].values(),flush=True)
        finally:
            pool.shutdown(cancel_futures=True)
    selected={cones[i]:result[cones[i]] for i in order}
    for code,row in selected.items():
        if row[columns[0]]!=1044 or done[code]!=shards:
            raise ValueError(f"incomplete cone {code}")
        if "candidate_extensions" in row:
            row["candidate_extensions"].sort(key=lambda graph:graph["adjacency"])
    return result if band is None else selected


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker",type=Path)
    parser.add_argument("--maximum",type=int,choices=(17,18,19),default=19)
    parser.add_argument("--jobs",type=int,default=6)
    parser.add_argument("--shards",type=int,default=12)
    parser.add_argument("--cache",type=Path)
    parser.add_argument("--individual-witnesses",action="store_true")
    parser.add_argument("--without-automorphisms",action="store_true")
    parser.add_argument("--reverse-work",action="store_true",
                        help="start at the opposite end when sharing a shard cache")
    parser.add_argument("--fill-cache-band",type=int,nargs=2,metavar=("START","END"),
                        help="fill only a half-open band in the work queue")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--save",action="store_true")
    mode.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.jobs<1 or not 1<=args.shards<=1044:
        parser.error("expected positive jobs and 1..1044 exterior shards")
    if args.fill_cache_band and (args.cache is None or args.save or args.check):
        parser.error("a partial band fills the shard cache only")
    mode="--stars" if args.maximum==19 else ("--modular" if args.without_automorphisms else "--sym")
    if args.individual_witnesses:
        mode="--support"
    result=run(args.checker.resolve(),args.jobs,args.shards,args.cache,mode,args.maximum,
               args.reverse_work,args.fill_cache_band)
    receipt=Path(__file__).with_name(f"m{args.maximum}_masks.json")
    if args.save:
        receipt.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    if args.check and result!=json.loads(receipt.read_bytes()):
        raise ValueError("saved receipt differs")
