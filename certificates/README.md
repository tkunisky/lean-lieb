# Exact Rational Certificates for Lieb Permanental Dominance

This directory holds the complete, self-contained rational certificate archive and standalone exact-arithmetic verifiers behind the bounded-Durfee-rank theorem ($\delta(\lambda) \le 13$, all orders $n$, hence $n \le 195$) and the small-order theorem ($n \le 211$) in the first version of the accompanying paper (`paper/paper.tex`).

All **237** compressed archive files (**49.36 MB** total) sit strictly inside the two soundness theorems proved in Section 5 of the paper and formalized in Lean 4, and every archive replays in full in exact rational arithmetic with the verifiers in `verifiers/`, by the commands below.

## Cross-Reference: Certificates $\leftrightarrow$ Paper $\leftrightarrow$ Lean

| Directory | Milestone | Paper Reference | Lean 4 Soundness Theorem | Files | Size |
|---|---|---|---|---:|---:|
| `d08_10_product/` | $\delta(\lambda) \le 10$ ($n \le 120$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 1 | <0.01 MB |
| `d11_product/` | $\delta(\lambda) = 11$ ($n \le 143$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 4 | 0.11 MB |
| `d12_product/` | $\delta(\lambda) = 12$ ($n \le 168$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 5 | 0.28 MB |
| `d13_durfee13/product_square13/` | $(13^{13})$ | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 4 | 0.53 MB |
| `d13_durfee13/product_other_widths/` | $\delta=13$, $q \notin \lbrace 14,16,18 \rbrace$ | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 6 | 0.50 MB |
| `d13_durfee13/tableau_w14/` | $\delta=13$, $q=14$ ($u=2..13$) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitStrong_sound` (`TableauExitSoundness.lean`) | 12 | 6.08 MB |
| `d13_durfee13/product_w16/` | $\delta=13$, $q=16$ (38,812 types) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 21 | 12.29 MB |
| `d13_durfee13/product_w18/` | $\delta=13$, $q=18$ (11,250 types) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 8 | 4.35 MB |
| `d14_orders_196_211/tableau_strong_196_201/` | $n \in [196, 201]$ (strong exits) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitStrong_sound` (`TableauExitSoundness.lean`) | 9 | 9.15 MB |
| `d14_orders_196_211/tableau_weak_202_211/` | $n \in [202, 211]$ (weak exits) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitWeak_sound` (`TableauExitSoundness.lean`) | 166 | 14.55 MB |
| `d14_orders_196_211/product_width_classes/` | $\delta=14$, $q=21$ rank prices | Thm 5.7(ii) (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 1 | 1.51 MB |

Note: the rank-14 short-second-row odd-width screen ($q \in \lbrace 15, 17, 19, 21 \rbrace$, $b \lt q$) requires no data archive; its exact C++ one-box screen lives in `verifiers/product_input/d14_rank_screen/screen.cpp`.

## Manifest Schema

`manifest.json` lists every archive with its `sha256`, `size_bytes`, `milestone`, `schema` (`product_price`, `tableau_strong`, or `tableau_weak`), `covers`, `paper_ref`, `lean_soundness`, and two status fields:

- `soundness_status`:
  - `lean_and_paper` — certificate validity and soundness proved in both the paper and Lean 4.
  - `lean_columns_cpp_screen` — every certificate column is proved sound in the paper and Lean 4, while the prefix/one-box enumeration sieve that reduces all restricted types to the packed file is executed in C++ (`verifiers/product_input/`).
- `replay_status`:
  - `independent_exact` — replayed in full in exact rational arithmetic by the verifiers under `verifiers/`. All 187 tableau exits replay with the Python/Bareiss verifier, and the 162 `.strict.gz` exits also replay with the C++/GMP kernel.

## Quick Verification Commands

Requirements: Python 3.8+, `gmpy2` (optional for exact Python Bareiss, speeds it up), and `g++` with `libgmp-dev` for the compiled GMP kernels.

```bash
# 1. Verify all 237 SHA-256 digests and the complete rank-14 core census for n = 196..211 (~1s)
python3 certificates/verifiers/verify_all.py --check-manifest

# 2. Run the independent exact Python/Bareiss verifier on a cross-milestone sample (~15s)
python3 certificates/verifiers/verify_all.py --sample-tableau

# 3. Replay all 162 strict weak exits (n = 203..211) with the exact C++/GMP kernel (~7 min)
python3 certificates/verifiers/verify_all.py --tableau-gmp

# 4. Regenerate all 23,284 width-21 one-box misses and replay d14_w21_rank_prices.txt.gz (~1 min)
python3 certificates/verifiers/verify_all.py --w21-rank

# 5. Replay any specific tableau exit with the independent exact Python/Bareiss verifier
python3 certificates/verifiers/verify_all.py --tableau-exact d13_durfee13/tableau_w14/d13_w14_u13_n182_rect.json.gz
```

## Replaying the Product-Input Archives

The quick commands cover the tableau exits and the width-21 archive. The other 49 product-input archives replay with the scripts under `verifiers/product_input/`, which has one directory for each stage of the proof. Run the commands below from the repository root, in any order. They need `g++` with `libgmp-dev`, and the replays at widths 16, 18 and 20 also need NumPy and SciPy (their arithmetic is exact, but the modules they load import both).

```bash
P=certificates/verifiers/product_input
C=certificates
T=$(mktemp -d)   # scratch directory for the screens and the compiled verifiers

# Durfee rank 10: the 3 remaining width-10 types (<1 s) and the hook-product bound, which needs no archive (4 s)
python3 $P/d10_marked/check.py
python3 $P/d10_hooks/check.py

# Durfee rank 11, even widths 16 to 26: hook-product bound, no archive (~1 min)
python3 $P/d10_hooks/eleven.py
# Durfee rank 11, widths 12 and 14: marked and parity certificates (~1 min)
python3 $P/d11_even/check.py
python3 $P/d11_even/residual.py
# Durfee rank 11, widths 11 and 13: the stored certificates, then the uniform rule that needs no archive (2 s)
python3 $P/d11_odd/replay.py
python3 $P/d11_odd/verify.py

# Durfee rank 12: even widths 24 to 30 by prefix screen (no archive, <5 s), odd widths 13 to 17 (~1 min), and even widths 12 to 22 (~9 min)
python3 $P/d12_even/run_interval.py 24 26 28 30
python3 $P/d12_odd/verify.py
python3 $P/d12_even/verify.py

# Durfee rank 13, the square (13^13): the screen and its coverage by the archives (~1.5 min), then each archive (~4.5 min)
python3 $P/d13_square/coverage.py
python3 $P/d13_square/verify_archives.py $C/d13_durfee13/product_square13/d13_square13_rank.jsonl.gz
python3 $P/d13_square/verify_archives.py $C/d13_durfee13/product_square13/d13_square13_signed.jsonl.gz
python3 $P/d13_square/verify_archives.py $C/d13_durfee13/product_square13/d13_square13_shared.jsonl.gz

# Durfee rank 13, widths >= 21: width 21 one-box screen and even widths 22 to 34 prefix screen (no archive, ~15 s)
python3 $P/d13_odd/odd_widths.py 21 --dir $T
python3 $P/d13_odd/interval.py 34 32 30 28 26 24 22 --output-dir $T

# Durfee rank 13, widths 15, 17 and 19: each archive (~6.5 min), then the screens and their coverage (~9.5 min)
python3 $P/d13_square/verify_archives.py --width 15 $C/d13_durfee13/product_other_widths/d13_w15_rank.jsonl.gz
python3 $P/d13_square/verify_archives.py --width 15 $C/d13_durfee13/product_other_widths/d13_w15_signed.jsonl.gz
python3 $P/d13_square/verify_archives.py --width 17 $C/d13_durfee13/product_other_widths/d13_w17_rank.jsonl.gz
python3 $P/d13_square/verify_archives.py --width 19 $C/d13_durfee13/product_other_widths/d13_w19_rank.jsonl.gz
python3 $P/d13_odd/odd_widths.py 15 17 19 --dir $T
python3 $P/d13_odd/coverage.py $T

# Durfee rank 13, width 20: prefix screen, slice test, then the 152 stored certificates (~4 min)
python3 $P/d13_packed/check.py 20 --dir $T
python3 $P/d13_packed/leaves.py 20 $T
python3 $P/d13_packed/mixed_height.py $T/leaves-20.txt $C/d13_durfee13/product_other_widths/d13_w20_proof.jsonl.gz --replay

# Durfee rank 13, width 18: all 11,250 packed types and the 6,188 cores through order 234 (~9 min)
bash $P/d13_w18/build-bounded-replay.sh $T/w18
python3 $P/d13_w18/coverage.py $T/w18/replay 234 \
  $C/d13_durfee13/product_w18/{through193,194-195,above195,previously-signed}.gz \
  --mixed $C/d13_durfee13/product_w18/{mixed-high,mixed-198,extra-18}.jsonl.gz

# Durfee rank 13, width 16: all 38,812 packed types and the 455 cores through order 208 (~23 min),
# then the 216 types of order at least 188 on their own (8 s)
bash $P/d13_w16/build-search.sh $T/w16
python3 $P/d13_w16/coverage.py $T/w16/verify 208 --all
python3 $P/d13_w16_tail/verify.py
```

`d13_durfee13/product_other_widths/d13_checkpoint.json.gz` holds the SHA-256 digests of the packed type lists at widths 16 and 18, and the width-16 and width-18 replays check their lists against it. `verifiers/product_input/d11_corner/verify.py` is a second proof of the width-12 cases at Durfee rank 11 by an explicit rule. It reads no archive, and `python3 $P/d11_corner/verify.py 2` takes about 6 minutes on two processes.
