#!/usr/bin/env bash
# Run in the project root. The argument is a configured nauty 2.9.3 source tree.
set -euo pipefail
root=$(pwd)
nauty=$(realpath "${1:?pass the path to nauty2_9_3}")
out="$root/.lake/t13"
mkdir -p "$out"
cd "$nauty"
make -s geng
gcc -O3 -march=native -DWORDSIZE=32 -DMAXN=WORDSIZE -I"$root/research/t13" \
    '-DPLUGIN="core_plugin.h"' geng.c gtoolsW.o nautyW1.o nautilW1.o \
    naugraphW1.o schreierW.o naurng.o -o "$out/core_geng"
g++ -O3 -march=native -std=c++20 "$root/research/t11/check.cpp" -o "$out/core_check"
