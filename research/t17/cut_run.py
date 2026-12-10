"""Run disjoint geng residue classes through the marked residual checker."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("order",type=int)
    p.add_argument("target",type=int)
    p.add_argument("--generator",type=Path,required=True)
    p.add_argument("--checker",type=Path,required=True)
    p.add_argument("--shards",type=int,default=1)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    if min(args.shards,args.jobs)<=0: p.error("positive shard and job counts required")
    generator, checker=args.generator.resolve(), args.checker.resolve()
    fingerprint=sha256(generator.read_bytes()+checker.read_bytes()).hexdigest()[:20]
    cache=args.out.parent / f"cut-cache-{args.order}-{args.target}-{args.shards}-{fingerprint}"
    cache.mkdir(parents=True,exist_ok=True)
    def shard(i):
        stem=cache/f"{i:04}"
        stats, examples=stem.with_suffix(".json"),stem.with_suffix(".txt")
        if not stats.exists():
            with tempfile.TemporaryDirectory(dir=cache) as temp:
                temp=Path(temp)
                with (temp/"examples").open("wb") as output:
                    gen=subprocess.Popen([generator,"-q",str(args.order),f"{i}/{args.shards}"],stdout=subprocess.PIPE)
                    try:
                        out=subprocess.run([checker,str(args.order),str(args.target),"--examples"],
                                           stdin=gen.stdout,stdout=subprocess.PIPE,stderr=output,check=True)
                    finally:
                        gen.stdout.close()
                        code=gen.wait()
                    if code: raise RuntimeError(("geng",i,code))
                j=json.loads(out.stdout)
                assert j["order"]==args.order and j["deletion_target"]==args.target
                assert len((temp/"examples").read_bytes().splitlines())==j["surviving_profiles"]
                (temp/"examples").replace(examples)
                (temp/"stats").write_bytes(out.stdout)
                (temp/"stats").replace(stats)
        return json.loads(stats.read_bytes()),examples.read_bytes()

    rows=[None]*args.shards
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs={pool.submit(shard,i):i for i in range(args.shards)}
        for count,job in enumerate(as_completed(jobs),1):
            rows[jobs[job]]=job.result()
            if count%8==0 or count==len(rows): print(f"{count}/{len(rows)}",flush=True)
    counts={k:sum(j[k] for j,_ in rows) for k in ("graphs","surviving_graphs","surviving_profiles")}
    args.out.with_suffix(".txt").write_bytes(b"".join(b for _,b in rows))
    args.out.write_bytes((json.dumps(dict(order=args.order,deletion_target=args.target,
                                          shards=args.shards,**counts),indent=2)+"\n").encode())
    print(counts,flush=True)


if __name__=="__main__": main()
