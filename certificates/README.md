# Exact Rational Certificates for Lieb Permanental Dominance

This directory holds the complete, self-contained rational certificate archive and standalone exact-arithmetic verifiers behind the bounded-Durfee-rank theorem ($\delta(\lambda) \le 13$, all orders $n$, hence $n \le 195$) and the small-order theorem ($n \le 211$) in the accompanying paper (`paper/paper.tex`).

All **237** compressed archive files (**49.36 MB** total) sit strictly inside the two soundness theorems proved in Section 5 of the paper and formalized in Lean 4, and every archive has been independently replayed in full in exact rational arithmetic.

## Cross-Reference: Certificates $\leftrightarrow$ Paper $\leftrightarrow$ Lean

| Directory | Milestone | Paper Reference | Lean 4 Soundness Theorem | Files | Size |
|---|---|---|---|---:|---:|
| `d08_10_product/` | $\delta(\lambda) \le 10$ ($n \le 120$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 1 | <0.01 MB |
| `d11_product/` | $\delta(\lambda) = 11$ ($n \le 143$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 4 | 0.11 MB |
| `d12_product/` | $\delta(\lambda) = 12$ ($n \le 168$) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 5 | 0.28 MB |
| `d13_durfee13/product_square13/` | $(13^{13})$ | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 4 | 0.53 MB |
| `d13_durfee13/product_other_widths/` | $\delta=13$, $q \notin \{14,16,18\}$ | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 6 | 0.50 MB |
| `d13_durfee13/tableau_w14/` | $\delta=13$, $q=14$ ($u=2..13$) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitStrong_sound` (`TableauExitSoundness.lean`) | 12 | 6.08 MB |
| `d13_durfee13/product_w16/` | $\delta=13$, $q=16$ (38,812 types) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 21 | 12.29 MB |
| `d13_durfee13/product_w18/` | $\delta=13$, $q=18$ (11,250 types) | Thm 5.7 (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 8 | 4.35 MB |
| `d14_orders_196_211/tableau_strong_196_201/` | $n \in [196, 201]$ (strong exits) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitStrong_sound` (`TableauExitSoundness.lean`) | 9 | 9.15 MB |
| `d14_orders_196_211/tableau_weak_202_211/` | $n \in [202, 211]$ (weak exits) | Thm 5.5 (`thm:tableau-sound`), Table 2 | `Lieb.Durfee.tableauExitWeak_sound` (`TableauExitSoundness.lean`) | 166 | 14.55 MB |
| `d14_orders_196_211/product_width_classes/` | $\delta=14$, $q=21$ rank prices | Thm 5.7(ii) (`thm:price-sound`), Table 2 | `Lieb.Durfee.firstRow_height_drop_of_productCerts` (`ProductInputSoundness.lean`) | 1 | 1.51 MB |

Note: the rank-14 short-second-row odd-width screen ($q \in \{15, 17, 19, 21\}$, $b \lt q$) requires no data archive; its exact C++ one-box screen lives in `verifiers/product_input/d14_rank_screen/screen.cpp`.

## Manifest Schema

`manifest.json` lists every archive with its `sha256`, `size_bytes`, `milestone`, `schema` (`product_price`, `tableau_strong`, or `tableau_weak`), `covers`, `paper_ref`, `lean_soundness`, and two status fields:

- `soundness_status`:
  - `lean_and_paper` — certificate validity and soundness proved in both the paper and Lean 4.
  - `lean_columns_cpp_screen` — every certificate column is proved sound in the paper and Lean 4, while the prefix/one-box enumeration sieve that reduces all restricted types to the packed file is executed in C++ (`verifiers/product_input/`).
- `replay_status`:
  - `independent_exact` — replayed in full in exact rational arithmetic by two independent implementations (for every single file in this archive).

## Quick Verification Commands

Requirements: Python 3.8+, `gmpy2` (optional for exact Python Bareiss, speeds it up), and `g++` with `libgmp-dev` for the compiled GMP kernels.

```bash
# 1. Verify all 237 SHA-256 digests and the complete rank-14 core census for n = 196..211 (~1s)
python3 certificates/verifiers/verify_all.py --check-manifest

# 2. Run the independent exact Python/Bareiss verifier on a cross-milestone sample (~15s)
python3 certificates/verifiers/verify_all.py --sample-tableau

# 3. Replay all 162 strict weak exits (n = 203..211) with the exact C++/GMP kernel (~2 min)
python3 certificates/verifiers/verify_all.py --tableau-gmp

# 4. Regenerate all 23,284 width-21 one-box misses and replay d14_w21_rank_prices.txt.gz (~1 min)
python3 certificates/verifiers/verify_all.py --w21-rank

# 5. Replay any specific tableau exit with the independent exact Python/Bareiss verifier
python3 certificates/verifiers/verify_all.py --tableau-exact d13_durfee13/tableau_w14/d13_w14_u13_n182_rect.json.gz
```
