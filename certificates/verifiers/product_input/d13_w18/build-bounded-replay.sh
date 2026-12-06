#!/bin/bash
# Build the upper-bound verifier of Theorem 5.7 for width 18, retaining GMP for the gap.
set -euo pipefail
out=$(realpath -m "$1")
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
cp "$here/../d13_packed/local.cpp" "$out/quicklocal.cpp"
cp "$here/../d13_packed/corners.cpp" "$out/lazycorner.cpp"
patch -s "$out/lazycorner.cpp" < "$here/../d13_w16/corner-kernel.patch"
cp "$here/verify.cpp" "$out/fastverify.cpp"
patch -s "$out/fastverify.cpp" < "$here/../d13_w16/replay.patch"
sed -i 's/if(q!=16)/if(q!=18)/' "$out/fastverify.cpp"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/fastverify.cpp" -lgmpxx -lgmp -o "$out/replay"
