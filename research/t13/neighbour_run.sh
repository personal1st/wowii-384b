#!/usr/bin/env bash
# Use an unpacked nauty 2.9.3 directory after ./configure and make geng.
set -eu
nauty=$(cd "${1:?pass the configured nauty directory}" && pwd)
project=$(cd "$(dirname "$0")/../.." && pwd)
out=${2:-"$project/.lake/t13"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$nauty"
cc -O3 -I. -DMAXN=WORDSIZE -DWORDSIZE=32 -DPRUNE=prune_cone \
  geng.c "$project/research/t13/neighbour_prune.c" gtoolsW.o nautyW1.o \
  nautilW1.o naugraphW1.o schreierW.o naurng.o -o "$out/neighbour-geng"
cd "$out"
for n in {6..12}; do
  maxedges=$((n * (n - 1) / 2))
  ./neighbour-geng -d1D6 "$n" "12:$maxedges" "neighbours-$n.g6"
done
cat neighbours-{6,7,8,9,10,11,12}.g6 > cones.g6
sha256sum cones.g6
