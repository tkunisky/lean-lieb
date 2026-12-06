#!/usr/bin/env bash
# Run leanprover/comparator on LiebChallenges/comparator.json, including the NanoDa kernel.
# Adapted from the verification script of github.com/scottnarmstrong/elboim-sly (Apache-2.0).
# Usage: scripts/verify_comparator.sh
#
# Environment:
#   COMPARATOR_BIN, COMPARATOR_LEAN4EXPORT  existing toolchain-compatible binaries (otherwise the
#                                           pinned commits below are cloned and built in the cache)
#   COMPARATOR_LANDRUN, COMPARATOR_NANODA   landrun and nanoda_bin (default: found in PATH)
#   LIEB_COMPARATOR_CACHE                   tool cache (default: ~/.cache/lieb-comparator)
#   LEAN_NUM_THREADS                        threads for the prebuild and the comparator (default 2)
set -euo pipefail
if [ "$#" -ne 0 ]; then
  echo "usage: scripts/verify_comparator.sh" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
config=LiebChallenges/comparator.json
cache=${LIEB_COMPARATOR_CACHE:-"$HOME/.cache/lieb-comparator"}
# The last commits of comparator and lean4export on the v4.34 toolchain line.
comparator_commit=d03acab154d269c06e60e4de7e4cc85deebff94b
lean4export_commit=076e8e57707e813375e8f9da8bf989799ace9680

comparator=${COMPARATOR_BIN:-"$cache/comparator/.lake/build/bin/comparator"}
lean4export=${COMPARATOR_LEAN4EXPORT:-"$cache/lean4export/.lake/build/bin/lean4export"}
checkout_tool() {
  local name=$1 commit=$2
  mkdir -p "$cache"
  [ -d "$cache/$name/.git" ] || git clone -q --filter=blob:none \
    "https://github.com/leanprover/$name.git" "$cache/$name"
  git -C "$cache/$name" fetch -q --depth 1 origin "$commit"
  git -C "$cache/$name" checkout -q --force --detach "$commit"
  cp "$root/lean-toolchain" "$cache/$name/lean-toolchain"
  [ -x "$cache/$name/.lake/build/bin/$name" ] || \
    (cd "$cache/$name" && LEAN_NUM_THREADS=2 nice -n 10 lake build "$name")
}
if [ -z "${COMPARATOR_BIN:-}" ]; then
  checkout_tool comparator "$comparator_commit"
fi
if [ -z "${COMPARATOR_LEAN4EXPORT:-}" ]; then
  checkout_tool lean4export "$lean4export_commit"
fi
landrun=${COMPARATOR_LANDRUN:-$(command -v landrun || true)}
nanoda=${COMPARATOR_NANODA:-$(command -v nanoda_bin || true)}
for tool in "$comparator" "$lean4export" "$landrun" "$nanoda"; do
  [ -n "$tool" ] && [ -x "$tool" ] || {
    echo "error: comparator, lean4export, landrun and nanoda_bin must be executable" >&2
    exit 1
  }
done

cd "$root"
[ -f "$config" ] || { echo "error: $config not found" >&2; exit 1; }
python3 scripts/build_challenge.py --check

# Discard only the challenge library's artifacts so both environments are freshly built.
rm -rf "$root/.lake/build/lib/lean/LiebChallenges" "$root/.lake/build/ir/LiebChallenges"
echo "=== comparator: LiebChallenges"
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} nice -n 10 \
  lake build LiebChallenges.Challenge LiebChallenges.Solution < /dev/null || {
  echo "=== LiebChallenges: FAIL (build)"; exit 1;
}
if COMPARATOR_LEAN4EXPORT="$lean4export" COMPARATOR_NANODA="$nanoda" \
  COMPARATOR_LANDRUN="$landrun" LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} \
  nice -n 10 lake env "$comparator" "$config"; then
  echo "=== LiebChallenges: PASS"
else
  echo "=== LiebChallenges: FAIL"; exit 1
fi
