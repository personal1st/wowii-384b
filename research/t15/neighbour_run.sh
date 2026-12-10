#!/usr/bin/env bash
# Run using a nauty 2.9.3 source tree previously configured and built with make geng.
set -euo pipefail
src=$(cd "${1:?supply a configured nauty 2.9.3 directory}" && pwd)
project=$(cd "$(dirname "$0")/../.." && pwd)
out=${2:-"$project/.lake/t15"}
atlas=
if [[ $# -ge 3 ]]; then atlas=$(realpath "${3}"); fi
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$src"
cc -O3 -I"$project/research/t15" -DMAXN=WORDSIZE -DWORDSIZE=32 \
  '-DPLUGIN="neighbour_plugin.h"' geng.c gtoolsW.o nautyW1.o nautilW1.o \
  naugraphW1.o schreierW.o naurng.o -o "$out/neighbour-fast"
c++ -O3 -std=c++20 "$project/research/t15/neighbour_check.cpp" -o "$out/neighbour-check"
cd "$out"
for n in {6..13}; do
  ./neighbour-fast -d1D7 "$n" "14:$((n*(n-1)/2))" "neighbours-$n.g6"
done
if [[ -n "$atlas" ]]; then
  cp "$atlas" neighbours-14.g6
else
  python3 -B "$project/research/t15/neighbour_fourteen.py" --out neighbours-14.g6
fi
cat neighbours-{6..14}.g6 > cones.g6
./neighbour-check --verify < cones.g6 > neighbour-degrees.json
for n in {6..10}; do
  "$src/geng" -qd1D7 "$n" "14:$((n*(n-1)/2))" | ./neighbour-check --filter | cmp - "neighbours-$n.g6"
done
sha256sum cones.g6
