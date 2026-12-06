#!/usr/bin/env python3
"""Unified certificate verifier for lean-lieb (Durfee rank <= 13 and all orders n <= 211).

Examples:
  python3 certificates/verifiers/verify_all.py --check-manifest
  python3 certificates/verifiers/verify_all.py --sample-tableau
  python3 certificates/verifiers/verify_all.py --tableau-gmp
  python3 certificates/verifiers/verify_all.py --w21-rank
  python3 certificates/verifiers/verify_all.py --tableau-exact d13_durfee13/tableau_w14/d13_w14_u13_n182_rect.json.gz
"""
import argparse
import gzip
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "manifest.json"
VERIFIERS = ROOT / "verifiers"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def raw_criterion(q: int, b: int, r: int = 13) -> bool:
    K = 2 * (b // 2)
    if K == 0:
        return True
    return comb(r + K - 1, K) * comb(q + b - 2, K) <= comb(q, K) * comb(r + 2 * q + b - 2, K)


def partitions_into_at_most(n: int, maxpart: int, slots: int):
    if n == 0:
        yield ()
        return
    if slots == 0:
        return
    for x in range(min(n, maxpart), 0, -1):
        if n - x <= x * (slots - 1):
            for rest in partitions_into_at_most(n - x, x, slots - 1):
                yield (x,) + rest


def cores_of_order(n: int, d: int):
    for w in partitions_into_at_most(n - d * d, n, d):
        yield tuple(d + (w[i] if i < len(w) else 0) for i in range(d))


def check_manifest() -> None:
    data = json.loads(MANIFEST.read_text())
    entries = data["certificates"]
    assert len(entries) == data["total_files"], "manifest total_files mismatch"
    total_bytes = 0
    indexed_tableau_sources = set()
    for e in entries:
        p = ROOT / e["path"]
        assert p.exists(), f"Missing certificate file: {e['path']}"
        sz = p.stat().st_size
        assert sz == e["size_bytes"], f"Size mismatch for {e['path']}: {sz} != {e['size_bytes']}"
        digest = sha256_file(p)
        assert digest == e["sha256"], f"SHA-256 mismatch for {e['path']}"
        total_bytes += sz
        if e["schema"] in ("tableau_strong", "tableau_weak"):
            with gzip.open(p, "rt") as f:
                indexed_tableau_sources.add(tuple(json.load(f)["source"]))
    assert total_bytes == data["total_bytes"], "manifest total_bytes mismatch"
    print(f"[OK] Verified all {len(entries)} manifest files and SHA-256 digests ({total_bytes / 1e6:.2f} MB).")

    # Verify complete coverage of all rank-14 cores for orders 196..211
    raw_tot = class_tot = exit_tot = 0
    for n in range(196, 212):
        for c in cores_of_order(n, 14):
            q, b = c[0], c[1]
            if raw_criterion(q, b, 13):
                raw_tot += 1
            elif c in indexed_tableau_sources:
                exit_tot += 1
            elif (q in (15, 17, 19) and b < q) or q == 21:
                class_tot += 1
            else:
                raise AssertionError(f"Uncovered rank-14 core at n={n}: {c}")
    print(
        f"[OK] Rank-14 core census for n=196..211 complete: "
        f"{raw_tot} raw, {class_tot} width-class (short 2nd row + w21), {exit_tot} individual exits, 0 missing."
    )


def run_tableau_exact(paths) -> None:
    script = VERIFIERS / "tableau_exit" / "verify_tableau_exact.py"
    cmd = [sys.executable, str(script)] + [str(p) for p in paths]
    subprocess.run(cmd, check=True)


def run_tableau_gmp(paths) -> None:
    script = VERIFIERS / "tableau_exit" / "verify_tableau_gmp.py"
    cmd = [sys.executable, str(script)] + [str(p) for p in paths]
    subprocess.run(cmd, check=True)


def run_w21_rank() -> None:
    script = VERIFIERS / "product_input" / "d14_rank_screen" / "verify_w21_rank.py"
    archive = ROOT / "d14_orders_196_211" / "product_width_classes" / "d14_w21_rank_prices.txt.gz"
    subprocess.run([sys.executable, str(script), "21", str(archive)], check=True)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check-manifest", action="store_true", help="Verify SHA-256 checksums and rank-14 core census (n<=211).")
    p.add_argument("--sample-tableau", action="store_true", help="Run exact Python/Bareiss replay on a cross-milestone sample.")
    p.add_argument("--tableau-exact", nargs="*", help="Run exact Python/Bareiss replay on given paths (or all 187 exits if omitted).")
    p.add_argument("--tableau-gmp", nargs="*", help="Run exact C++/GMP replay on given .strict.gz paths (or all 162 strict exits if omitted).")
    p.add_argument("--w21-rank", action="store_true", help="Regenerate width-21 one-box misses and replay d14_w21_rank_prices.txt.gz.")
    args = p.parse_args()

    if not any([args.check_manifest, args.sample_tableau, args.tableau_exact is not None, args.tableau_gmp is not None, args.w21_rank]):
        args.check_manifest = True

    if args.check_manifest:
        check_manifest()

    if args.sample_tableau:
        sample = [
            ROOT / "d13_durfee13/tableau_w14/d13_w14_u12_n181.json.gz",
            ROOT / "d13_durfee13/tableau_w14/d13_w14_u13_n182_rect.json.gz",
            ROOT / "d14_orders_196_211/tableau_strong_196_201/n196_square14.json.gz",
            ROOT / "d14_orders_196_211/tableau_strong_196_201/n197_w1.json.gz",
            ROOT / "d14_orders_196_211/tableau_weak_202_211/n203/n203_w1-1-1-1-1-1-1.strict.gz",
        ]
        run_tableau_exact(sample)

    if args.tableau_exact is not None:
        if args.tableau_exact:
            targets = [Path(x) if Path(x).is_absolute() else ROOT / x for x in args.tableau_exact]
        else:
            data = json.loads(MANIFEST.read_text())
            targets = [ROOT / e["path"] for e in data["certificates"] if e["schema"] in ("tableau_strong", "tableau_weak")]
        run_tableau_exact(targets)

    if args.tableau_gmp is not None:
        if args.tableau_gmp:
            targets = [Path(x) if Path(x).is_absolute() else ROOT / x for x in args.tableau_gmp]
        else:
            data = json.loads(MANIFEST.read_text())
            targets = [ROOT / e["path"] for e in data["certificates"] if e["path"].endswith(".strict.gz")]
        run_tableau_gmp(targets)

    if args.w21_rank:
        run_w21_rank()


if __name__ == "__main__":
    main()
