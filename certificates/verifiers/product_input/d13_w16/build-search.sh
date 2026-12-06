#!/bin/bash
# Build in the caller's scratch directory; the repository copies stay read-only.
set -euo pipefail
out=$(realpath -m "$1")
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
cp "$here/../d13_packed/local.cpp" "$out/quicklocal.cpp"
patch -s "$out/quicklocal.cpp" < "$here/row-kernel.patch"
cp "$here/../d13_packed/corners.cpp" "$out/lazycorner.cpp"
patch -s "$out/lazycorner.cpp" < "$here/corner-kernel.patch"
cp "$here/../d13_packed/signed_prices.cpp" "$out/search.cpp"
patch -s "$out/search.cpp" < "$here/../d13_w18/capture.patch"
patch -s "$out/search.cpp" < "$here/width16-search.patch"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/search.cpp" -lgmpxx -lgmp -o "$out/search"
cp "$here/../d13_w18/verify.cpp" "$out/fastverify.cpp"
patch -s "$out/fastverify.cpp" < "$here/replay.patch"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/fastverify.cpp" -lgmpxx -lgmp -o "$out/verify"
cp "$out/lazycorner.cpp" "$out/multicorner.cpp"
patch -s "$out/multicorner.cpp" < "$here/multi-corner.patch"
cp "$out/search.cpp" "$out/multi.cpp"
patch -s "$out/multi.cpp" < "$here/multi-search.patch"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/multi.cpp" -lgmpxx -lgmp -o "$out/multi"
cp "$out/multi.cpp" "$out/allexact.cpp"
patch -s "$out/allexact.cpp" < "$here/exact-search.patch"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/allexact.cpp" -lgmpxx -lgmp -o "$out/exact"
cp "$out/fastverify.cpp" "$out/higherverify.cpp"
patch -s "$out/higherverify.cpp" < "$here/higher-mark-replay.patch"
g++ -O3 -std=c++17 -I"$here/../d13_packed" "$out/higherverify.cpp" -lgmpxx -lgmp -o "$out/verify-higher"
