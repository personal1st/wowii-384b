"""Build a target-14 variant, then replay the graph it actually returns."""
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

import networkx as nx


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default="c++", help="C++20 compiler (cl in a VS developer prompt)")
    args = parser.parse_args()
    production = (HERE / "extensions.cpp").read_bytes()
    source = production.decode()
    for old, new in (
        ("target = 15", "target = 14"),
        ("std::max(f,13)", "std::max(f,12)"),
        ("std::max(13,std::popcount", "std::max(12,std::popcount"),
        ("overlap>1", "overlap>2"),
        ("std::popcount(next_outer & ~Values{3})>1", "std::popcount(next_outer & ~Values{3})>2"),
        ("maximum<14", "maximum<13"),
    ):
        if source.count(old) != 1:
            raise RuntimeError("source has changed; review threshold specialization " + old)
        source = source.replace(old, new)
    previous = json.loads((HERE / "theory_control.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        cpp = base / "control.cpp"
        inp = base / "input.g6"
        exe = base / "control.exe"
        cpp.write_bytes(source.encode())
        inp.write_bytes((previous["neighbourhood_graph6"] + "\n").encode())
        if Path(args.cxx).stem.lower() == "cl":
            cmd = [args.cxx, "/nologo", "/EHsc", "/O2", "/std:c++20",
                   "/I" + str(HERE), "/Fe:" + str(exe), str(cpp)]
        else:
            cmd = [args.cxx, "-std=c++20", "-O2", "-I", str(HERE), str(cpp), "-o", str(exe)]
        subprocess.run(cmd, cwd=base, check=True)
        run = subprocess.run([str(exe), str(inp)], cwd=base, text=True, capture_output=True)
    prefix = "COUNTEREXAMPLE adjacency:"
    line = next((line for line in run.stderr.splitlines() if line.startswith(prefix)), None)
    if run.returncode != 1 or line is None:
        raise RuntimeError(f"positive test did not return an obstruction: {run.stderr}")
    rows = [int(v) for v in line.removeprefix(prefix).split()]
    g = nx.Graph()
    g.add_nodes_from(range(len(rows)))
    for i, row in enumerate(rows):
        for j in range(len(rows)):
            if row >> j & 1:
                assert i != j and rows[j] >> i & 1
                g.add_edge(i, j)
    assert nx.is_connected(g)
    tau = nx.triangles(g)
    assert len(set(tau.values())) == 14
    center = max(tau, key=tau.get)
    neighbourhood = g.subgraph(g[center]).copy()
    neighbourhood.remove_nodes_from(list(nx.isolates(neighbourhood)))
    expected = nx.from_graph6_bytes(previous["neighbourhood_graph6"].encode())
    assert nx.is_isomorphic(neighbourhood, expected)
    hist = [sum(all(len(set(g[i]).difference(s)) >= 2 for i in s)
                for s in combinations(g, r)) for r in range(len(g) + 1)]
    assert max(r for r, count in enumerate(hist) if count) == 7
    print(json.dumps({"source_sha256": hashlib.sha256(production).hexdigest(),
                      "input": previous["neighbourhood_graph6"],
                      "returned_graph6": nx.to_graph6_bytes(g, header=False).decode().strip(),
                      "removable_histogram": hist}, indent=2))


if __name__ == "__main__":
    main()
