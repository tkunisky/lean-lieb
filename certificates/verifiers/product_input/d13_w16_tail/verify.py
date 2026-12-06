"""Standalone exact verifier for all width-16 packed restricted types with N(z) >= 188.

Checks:
1. SHA-256 of d13_durfee13/product_w16/packed-16.txt.gz matches d13_durfee13/product_other_widths/d13_checkpoint.json.gz.
2. Extracts all packed width-16 types with N(z) = 172 + sum(h[13:]) >= 188
   (115 at order 188, 53 at 189, 48 at 190, 0 at 191..208; 216 total).
3. Verifies exact partition into 213 types in level-ge188.gz + 3 types in extra-ge188.jsonl.gz.
4. Compiles and runs d13_w18/verify.cpp on level-ge188.gz (all 213 types, exact GMP).
5. Runs d13_packed/mixed_height.py --replay on miss-ge188.txt + extra-ge188.jsonl.gz (all 3 types, exact Fraction).
"""
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
WIKI = HERE.parent
CERTIFICATES = HERE.parents[2]
ARCHIVES = CERTIFICATES / "d13_durfee13" / "product_w16"


def main():
    t0 = time.monotonic()
    with gzip.open(ARCHIVES / "packed-16.txt.gz", "rb") as stream:
        packed = stream.read()
    with gzip.open(CERTIFICATES / "d13_durfee13" / "product_other_widths" / "d13_checkpoint.json.gz", "rt") as stream:
        expected_sha = json.load(stream)["16"]["sha256"]
    got_sha = sha256(packed).hexdigest()
    assert got_sha == expected_sha, f"SHA mismatch: {got_sha} != {expected_sha}"
    print(f"SHA-256 of packed-16.txt.gz verified: {got_sha}")

    ge188_by_key = {}
    order_counts = Counter()
    for row in packed.decode().splitlines():
        z = tuple(map(int, row.split()))
        h = tuple(j - c for j, c in enumerate(z, 1))
        assert len(z) == 16 and 12 >= h[0] and h[-1] >= 1 and h == tuple(sorted(h, reverse=True))
        nmin = 172 + sum(h[13:])
        if nmin >= 188:
            key = sum(1 << (c + 11) for c in z)
            assert key not in ge188_by_key
            ge188_by_key[key] = (z, h[13:], nmin)
            order_counts[nmin] += 1

    print("Width-16 packed types with N(z) >= 188 by minimum order:", sorted(order_counts.items()))
    assert len(ge188_by_key) == 216

    with gzip.open(ARCHIVES / "level-ge188.gz", "rb") as stream:
        signed_bytes = stream.read()
    signed_keys = set()
    signed_terms = 0
    for line in signed_bytes.decode().splitlines():
        parts = line.split()
        key = int(parts[0])
        assert key in ge188_by_key and key not in signed_keys
        signed_keys.add(key)
        assert (len(parts) - 1) % 3 == 0
        signed_terms += (len(parts) - 1) // 3

    miss_lines = (HERE / "miss-ge188.txt").read_text().splitlines()
    extra_keys = set()
    for row in miss_lines:
        z = tuple(map(int, row.split()))
        key = sum(1 << (c + 11) for c in z)
        assert key in ge188_by_key and key not in signed_keys and key not in extra_keys
        extra_keys.add(key)

    assert signed_keys | extra_keys == set(ge188_by_key.keys())
    assert len(signed_keys) == 213 and len(extra_keys) == 3
    print(f"Exact partition verified: {len(signed_keys)} signed ({signed_terms} terms) + {len(extra_keys)} mixed = 216 types")

    with tempfile.TemporaryDirectory() as tmp:
        verifier = Path(tmp) / "verify_cpp"
        subprocess.run(
            ["g++", "-O3", "-std=c++17", f"-I{WIKI / 'd13_packed'}", str(WIKI / "d13_w18/verify.cpp"), "-lgmpxx", "-lgmp", "-o", str(verifier)],
            check=True,
        )
        res = subprocess.run([str(verifier), "16"], input=signed_bytes, capture_output=True, check=True)
        print("C++ exact GMP replay:", res.stdout.decode().strip())

    res2 = subprocess.run(
        [sys.executable, str(WIKI / "d13_packed/mixed_height.py"), str(HERE / "miss-ge188.txt"), str(ARCHIVES / "extra-ge188.jsonl.gz"), "--replay"],
        capture_output=True,
        text=True,
        check=True,
    )
    print("Python exact Fraction replay:", res2.stdout.strip())
    print(f"ALL 216 WIDTH-16 TYPES WITH N(z) >= 188 VERIFIED in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
