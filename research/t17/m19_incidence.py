"""Replay the root-only incidence bounds for the last three eight-degree catalogues."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from m21_catalogue import catalogue


def run(executable, workers, maximum):
    summary, cones, pairs = catalogue(maximum)
    print(summary, flush=True)
    for cone in cones.values():
        cone.update(basic=0, joint=0, incidence=0, unresolved=[])

    def batch(group):
        request = ''.join(f'{j} {w}\n' for j, w in group)
        proc = subprocess.run([executable, '--incidence-root'], input=request, text=True,
                              stdout=subprocess.PIPE, check=True)
        results = []
        if len(proc.stdout.splitlines()) != len(group):
            raise ValueError('incomplete batch')
        for (j, w), line in zip(group, proc.stdout.splitlines()):
            a, b, stage, nodes = line.split()
            if (j, w) != (a, b) or nodes != '1' or stage not in ('1', '2', '3', '4'):
                raise ValueError(line)
            results.append((j, w, int(stage)))
        return results

    keys = ['basic', 'joint', 'incidence']
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in pool.map(batch, [pairs[i::workers] for i in range(workers)]):
            for j, w, stage in result:
                if stage == 4:
                    cones[j]['unresolved'].append(w)
                else:
                    cones[j][keys[stage-1]] += 1
    for row in cones.values():
        row['unresolved'].sort()
        assert row['outside_cases'] == sum(row[k] for k in keys) + len(row['unresolved'])
    summary.update({k: sum(row[k] for row in cones.values()) for k in keys})
    summary['unresolved'] = sum(len(row['unresolved']) for row in cones.values())
    return dict(summary=summary, by_seed=cones)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--maximum', type=int, choices=(17,18,19), default=19)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run(args.executable.resolve(), args.jobs, args.maximum)
    receipt = Path(__file__).with_name(f'm{args.maximum}_incidence.json')
    if args.save:
        receipt.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    if args.check and result != json.loads(receipt.read_bytes()):
        raise ValueError('incidence receipt differs')
    print(result['summary'])
