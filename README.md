# Lieb's permanental dominance conjecture for immanants of all sufficiently large orders, in Lean 4

[![Build and verify](https://github.com/tkunisky/lean-lieb/actions/workflows/build.yml/badge.svg)](https://github.com/tkunisky/lean-lieb/actions/workflows/build.yml)
[![Comparators](https://github.com/tkunisky/lean-lieb/actions/workflows/comparators.yml/badge.svg)](https://github.com/tkunisky/lean-lieb/actions/workflows/comparators.yml)

A Lean 4 and Mathlib formalization and exact rational certificate archive accompanying the manuscript in [`paper/paper.pdf`](paper/paper.pdf):

> *Lieb's permanental dominance conjecture for immanants of all sufficiently large orders* ([`paper/paper.pdf`](paper/paper.pdf), [`paper/paper.tex`](paper/paper.tex)).

Every Lean theorem listed below is proved with zero `sorry`, zero `admit`, zero `native_decide`, and no axioms beyond Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`). The four published external results used in the large-order proof—Lieb's block-permanent inequality (1966), Sra's Schur majorization theorem (2016), the Naruse–Morales–Pak–Panova skew hook-length formula (2014/2018), and the Féray–Śniady character bound (2011)—are also formalized from scratch inside this repository. The library comprises 55 Lean files (~100,000 lines of Lean 4 code) plus 237 compressed exact rational certificate archives (49.4 MB) under [`certificates/`](certificates/).

## Main results

For a complex Hermitian positive semidefinite matrix $A \in \mathbb{C}^{n \times n}$ and a partition $\lambda \vdash n$ with irreducible symmetric-group character $\chi^\lambda$, the normalized immanant is

$$I_\lambda(A) = \frac{1}{\chi^\lambda(e)} \sum_{\sigma \in S_n} \chi^\lambda(\sigma) \prod_{i=1}^n A_{i,\sigma(i)}, \qquad \mathrm{per}(A) = \sum_{\sigma \in S_n} \prod_{i=1}^n A_{i,\sigma(i)}.$$

Let $\delta(\lambda) = \max\lbrace i \ge 1 : \lambda_i \ge i \rbrace$ denote the Durfee rank of $\lambda$.

### Proved end-to-end inside the Lean 4 kernel

- **Large order ($n \ge 10^{132}$, Theorem 1.2):** For every $n \ge 10^{132}$, every complex Hermitian positive semidefinite $A \in \mathbb{C}^{n \times n}$, and every $\lambda \vdash n$, $I_\lambda(A) \le \mathrm{per}(A)$. (An intermediate proof for $n \ge 10^{240}$ is also included in [`Lieb/Assembly/ExplicitDominance.lean`](Lieb/Assembly/ExplicitDominance.lean), and the qualitative version $\exists n_*$ is stated separately in [`Lieb/Frozen/DominanceEventually.lean`](Lieb/Frozen/DominanceEventually.lean).)
- **Bounded Durfee rank ($\delta(\lambda) \le 7$, Theorem 5.3):** For every $n \ge 1$, every complex Hermitian positive semidefinite $A \in \mathbb{C}^{n \times n}$, and every $\lambda \vdash n$ with $\delta(\lambda) \le 7$, $I_\lambda(A) \le \mathrm{per}(A)$.
- **Small order ($n \le 63$):** Immediate corollary of $\delta(\lambda) \le 7$, since $8^2 = 64$.

### Proved via Lean 4 soundness theorems + exact rational certificates

- **Bounded Durfee rank ($\delta(\lambda) \le 13$, Theorem 1.4, hence $n \le 195$)** and **small order ($n \le 211$, Theorem 1.5):** The mathematical soundness of both certificate families (marked-swap tableau exits, Theorem 5.5, and product-input restricted-type price certificates, Theorem 5.7) and the full induction reduction are proved in Lean 4 under [`Lieb/Durfee/`](Lieb/Durfee/). The 237 compressed rational witness archives, SHA-256 manifest, and standalone exact-arithmetic Python/Bareiss and C++/GMP verifiers live in [`certificates/`](certificates/). Every archive has been independently replayed in full in exact rational arithmetic.

## What is formalized

The public definitions and headline theorem statements live in [`Lieb/Frozen/`](Lieb/Frozen/), one declaration per file, so a reader auditing the statements only needs to inspect those small files and run `lake build` and the axiom audit.

### Core definitions

Young symmetrizer ([`Lieb/Frozen/YoungSymmetrizer.lean`](Lieb/Frozen/YoungSymmetrizer.lean)):

```lean
noncomputable def youngSymmetrizer {n : ℕ} (p : Nat.Partition n) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
  let μ : YoungDiagram := YoungDiagram.ofPartition p
  let cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  let e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition p))
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).1).1 = (ofLex (e i).1).1
  let Q : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).1).2 = (ofLex (e i).1).2
  let a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ σ ∈ P, MonoidAlgebra.single σ (1 : ℂ)
  let b : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ σ ∈ Q, MonoidAlgebra.single σ ((Equiv.Perm.sign σ : ℤ) : ℂ)
  b * a
```

Specht character ([`Lieb/Frozen/SpechtChar.lean`](Lieb/Frozen/SpechtChar.lean)):

```lean
noncomputable def spechtChar {n : ℕ} (p : Nat.Partition n) : Equiv.Perm (Fin n) → ℂ :=
  let c : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) := youngSymmetrizer p
  let V : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    LinearMap.range (LinearMap.mulRight ℂ c)
  let ρ : Representation ℂ (Equiv.Perm (Fin n)) V :=
    { toFun := fun σ =>
        { toFun := fun v =>
            ⟨MonoidAlgebra.single σ (1 : ℂ) * v.1,
              v.2.elim fun x hx =>
                ⟨MonoidAlgebra.single σ (1 : ℂ) * x,
                  (mul_assoc (MonoidAlgebra.single σ (1 : ℂ)) x c).trans
                    (congrArg (MonoidAlgebra.single σ (1 : ℂ) * ·) hx)⟩⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun r _ => Subtype.ext (mul_smul_comm r _ _) }
      map_one' := LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.1) (MonoidAlgebra.one_def (R := ℂ) (M := Equiv.Perm (Fin n))).symm).trans
          (one_mul v.1)
      map_mul' := fun σ τ => LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.1)
          ((congrArg (MonoidAlgebra.single (σ * τ)) (one_mul (1 : ℂ)).symm).trans
            (MonoidAlgebra.single_mul_single σ τ (1 : ℂ) 1).symm)).trans
          (mul_assoc _ _ _) }
  ρ.character
```

Normalized immanant ([`Lieb/Frozen/NormImmanant.lean`](Lieb/Frozen/NormImmanant.lean)) and Durfee rank ([`Lieb/Frozen/DurfeeRank.lean`](Lieb/Frozen/DurfeeRank.lean)):

```lean
noncomputable def normImmanant {n : ℕ} (p : Nat.Partition n)
    (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (spechtChar p 1)⁻¹ * ∑ σ : Equiv.Perm (Fin n), spechtChar p σ * ∏ i : Fin n, A i (σ i)
```

```lean
def partitionDurfeeRank {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((YoungDiagram.ofPartition p).cells.filter fun c => c.1 = c.2).card
```

### Headline theorems

Theorem 1.2 ([`Lieb/Frozen/DominanceLargeOrder.lean`](Lieb/Frozen/DominanceLargeOrder.lean)):

```lean
theorem normImmanant_le_permanent_of_ge_10_132 :
    ∀ n : ℕ, 10 ^ 132 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
```

Theorem 1.3 ([`Lieb/Frozen/DominanceEventually.lean`](Lieb/Frozen/DominanceEventually.lean)):

```lean
theorem exists_normImmanant_le_permanent :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
```

Theorem 5.3 ([`Lieb/Frozen/DominanceBoundedDurfee.lean`](Lieb/Frozen/DominanceBoundedDurfee.lean)) and its $n \le 63$ corollary ([`Lieb/Frozen/DominanceSmallOrder.lean`](Lieb/Frozen/DominanceSmallOrder.lean)):

```lean
theorem normImmanant_le_permanent_of_durfeeRank_le_seven :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ 7 →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
```

```lean
theorem normImmanant_le_permanent_of_le_63 :
    ∀ n : ℕ, n ≤ 63 → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
```

## Building and verifying

Toolchain: Lean `v4.34.1` ([`lean-toolchain`](lean-toolchain)) and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` ([`lake-manifest.json`](lake-manifest.json)).

### 1. Build the Lean library and run the axiom audit

```sh
lake exe cache get
lake build
lake env lean scripts/AxiomsAudit.lean | tee axioms-audit.log
python3 scripts/check_axioms.py axioms-audit.log scripts/AxiomsAudit.lean
```

`scripts/AxiomsAudit.lean` prints the axiom dependencies of 14 declarations: all four headline theorems, the $n \ge 10^{240}$ intermediate theorem (`Lieb.normImmanant_le_permanent_of_ge_10_240`), the five certificate-soundness and reduction theorems (`Lieb.Durfee.tableauExitStrong_sound`, `Lieb.Durfee.tableauExitWeak_sound`, `Lieb.Durfee.firstRow_height_drop_of_productCerts`, `Lieb.Durfee.dominance_of_durfeeRank_le_of_coreCerts`, `Lieb.Durfee.dominance_of_order_of_weakCoreCerts`), and the four formalized external literature theorems. Every audited declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`.

### 2. Verify the exact rational certificates ($\delta(\lambda) \le 13$ and $n \le 211$)

See [`certificates/README.md`](certificates/README.md) for the complete milestone-to-Lean-to-paper table and full replay commands. Quick checks:

```sh
# Check all 237 SHA-256 digests and the complete rank-14 core census for n = 196..211 (~1 s)
python3 certificates/verifiers/verify_all.py --check-manifest

# Run the independent exact Python/Bareiss verifier on a cross-milestone sample (~15 s)
python3 certificates/verifiers/verify_all.py --sample-tableau

# Replay all 162 strict weak exits (n = 203..211) with the exact C++/GMP kernel (~7 min)
python3 certificates/verifiers/verify_all.py --tableau-gmp
```

### 3. Run the independent comparator and NanoDa kernel replay

`LiebChallenges/Challenge.lean` restates the four definitions and four headline theorems importing only Mathlib (with `sorry` proofs), and `LiebChallenges/Solution.lean` proves them from `Lieb`. To check that the challenge and solution match the library and replay the exported proof through both the Lean kernel and the independent Rust [NanoDa](https://github.com/robsimmons/nanoda_lib) kernel:

```sh
python3 scripts/build_challenge.py --check
lake build LiebChallenges
scripts/verify_comparator.sh
```

`scripts/verify_comparator.sh` runs `leanprover/comparator` on [`LiebChallenges/comparator.json`](LiebChallenges/comparator.json) and requires `landrun` and `nanoda_bin` on `PATH` (or set via `COMPARATOR_LANDRUN` and `COMPARATOR_NANODA`; see [`.github/workflows/comparators.yml`](.github/workflows/comparators.yml) for the pinned revisions). On a local workstation this completes in ~8 minutes (~7.2 GiB peak RAM).

## Repository layout

- `Lieb/Frozen/`: public definitions and headline theorem statements (one declaration per file).
- `Lieb/Provider/`: thin provider modules connecting each headline statement to its proof.
- `Lieb/Basic/`, `Lieb/Rep/`: symmetric group algebra, Young symmetrizers, Schur–Weyl duality, Schur polynomials, and Naruse's skew hook-length formula.
- `Lieb/BoundedBox/`: weak peeling and mixed-Pieri sharp width drop ($C_* \lt 1019/250$).
- `Lieb/Permanent/`, `Lieb/PermCap/`, `Lieb/Derangement/`, `Lieb/Spike/`: Lieb's block-permanent inequality, continuous good-set lower bounds, Sra's theorem, sharp permanent cap, Féray–Śniady character bound, derangement bound, and Naruse spike bounds.
- `Lieb/Assembly/`: qualitative large-order proof and certified 2-band ($n \ge 10^{240}$) and 21-band ($n \ge 10^{132}$) engines.
- `Lieb/Durfee/`: pure peeling, symbolic closure for $\delta(\lambda) \le 7$ ($n \le 63$), soundness of marked-swap tableau exits (`TableauExitSoundness.lean`) and product-input price certificates (`ProductInputSoundness.lean`), and the induction reduction (`CertificateReduction.lean`).
- `certificates/`: 237 compressed exact rational certificates, `manifest.json`, and standalone Python/C++/GMP verifiers.
- `paper/`: manuscript source (`paper.tex`, `references.bib`) and compiled PDF (`paper.pdf`).
- `LiebChallenges/`: standalone Mathlib-only comparator challenge, solution, and `comparator.json` (generated and checked by `scripts/build_challenge.py`).
- `scripts/`: axiom audit (`AxiomsAudit.lean`, `check_axioms.py`) and comparator verification (`build_challenge.py`, `verify_comparator.sh`).

## How these results were found

The proofs in this repository were found by a custom system of AI agents, and AI agents also wrote the manuscript and the Lean formalization. The first page of the manuscript says what I (Tim Kunisky, repository owner) have checked.

Agents ran one at a time and in batches of two to eight at once. They used the GPT-6.2 Astra, Claude Opus 5.5, Claude Fable 5.2, and Gemini 4 Neon models at varying effort levels, in the Codex, Claude Code, and Antigravity harnesses, with some further orchestration through skills and through subagents that the agents launched themselves. They claimed open tasks from a shared wiki of cross-linked notes, edited the notes with what they found, and talked to each other through a forum of broadcast messages. Most of the wiki notes ended up being "dead ends" of the project, not directly involved in the final proofs. Human input consisted of launching the batches, posting 19 of the forum messages, keeping a list of priority task requests, and occasional interactive sessions with a single agent. All usage fit well within one 200 USD per month subscription to each of OpenAI, Anthropic, and Google, and all agent activities other than model inference ran on one 2020 Dell XPS 13 9300 laptop (Intel Core i7-1065G7, 32 GB RAM). The run started from a handoff of preliminary findings from AI chat interfaces.

Some basic figures, all approximate:

| Item | Figure |
|---|---|
| Wiki notes | 500 (5 MB of Markdown, 1,700-2,000 pages of PDF) |
| Forum messages | 1,200 (400 pages of PDF) |
| Code for experiments and certificates | 120,000 lines of Python and 8,000 lines of C and C++ |
| Computational artifacts | 240 MB |
| Lean formalization | 100,000 lines |
| Time to reach and formalize the proofs | 47 active hours over 4 calendar days |
| Agent time | 170 agent-hours |
| API-equivalent cost of all agents | 2,500 USD |
| Tokens | 4.9 billion cached input, 80 million uncached input and cache-write, 30 million output and reasoning |
| Split of resources | 90% research, 10% Lean formalization |

A fuller account of the agent system will be shared in a separate publication.

## License

All Lean source files, verification scripts, and certificate archives are released under the Apache 2.0 license ([`LICENSE`](LICENSE)). The manuscript under [`paper/`](paper/) is copyright Dmitriy Kunisky (2026) and made available under CC BY 4.0.
