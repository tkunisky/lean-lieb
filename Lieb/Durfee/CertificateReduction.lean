/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Lieb.Frozen.DurfeeRank
public import Lieb.Frozen.NormImmanant
public import Lieb.BoundedBox.SharpWidthDrop
public import Lieb.Durfee.BoundedDurfee
public import Lieb.Durfee.PurePeeling
public import Lieb.Durfee.TableauExitSoundness
public import Lieb.Durfee.ProductInputSoundness

/-!
# End-to-end certificate reduction for bounded Durfee rank and small orders

Combines the kernel-verified symbolic components of the bounded-Durfee-rank and small-order proofs:

* pure peeling onto Durfee cores (`Lieb.Durfee.PurePeeling`),
* the symbolic base case `δ(λ) ≤ 7` (`Lieb.Durfee.BoundedDurfee`),
* the raw binomial criterion and sharp width drop (`Lieb.BoundedBox.SharpWidthDrop`),
* marked-swap tableau-exit soundness (`Lieb.Durfee.TableauExitSoundness`), and
* product-input restricted-type price soundness (`Lieb.Durfee.ProductInputSoundness`).

Together these reduce permanental dominance at `δ(λ) ≤ D` (in particular `δ(λ) ≤ 13`, hence all
`n ≤ 195`) and at individual orders `n < (D + 2)^2` (in particular `n ≤ 211` above `δ(λ) ≤ 13`)
to finite exact rational checks on the archived witness files in `certificates/`.

## Main exports (`namespace Lieb.Durfee`)

* `Lieb.Durfee.IsDurfeeCore`: `d`-row core with every row of length at least `d`.
* `Lieb.Durfee.CoreStrongCert`: strong exit certificate for a `d`-row core (raw binomial test,
  product-input price certificates, or strong marked-swap tableau exit into `δ < d`).
* `Lieb.Durfee.CoreWeakCert`: strong certificate or weak marked-swap tableau exit for a `d`-row
  core (at least one positive output of rank `< d` or peeling to a strongly certified core).
* `Lieb.Durfee.dominance_of_durfeeRank_le_of_coreCerts`: induction from `δ ≤ 7` to `δ ≤ D`.
* `Lieb.Durfee.dominance_of_order_of_weakCoreCerts`: small-order dominance at any `n < (D + 2)^2`
  from `δ ≤ D` plus `CoreWeakCert` on every `(D + 1)`-row core of order `n`.
-/

public section

namespace Lieb.Durfee

open Finset
open scoped ComplexOrder

/-- A partition `μ ⊢ n` is a `d`-row Durfee core if its Young diagram has exactly `d` rows and
every row has length at least `d`. -/
def IsDurfeeCore {n : ℕ} (d : ℕ) (μ : Nat.Partition n) : Prop :=
  (YoungDiagram.ofPartition μ).colLen 0 = d ∧
    ∀ i < d, d ≤ (YoungDiagram.ofPartition μ).rowLen i

/-- Strong certificate showing that a `d`-row Durfee core `μ` (`d ≥ 2`) admits a convex exit onto
partitions of Durfee rank `< d`: either the raw binomial criterion (`SharpWidthDrop`), a family of
valid product-input restricted-type price certificates (`ProductInputSoundness`), or a valid strong
marked-swap tableau exit (`TableauExitSoundness`). -/
def CoreStrongCert {n : ℕ} (d : ℕ) (μ : Nat.Partition n) : Prop :=
  (1019 * (d - 1) ≤ 250 * (YoungDiagram.ofPartition μ).rowLen 0) ∨
  (2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2) = 0 ∨
    Nat.choose ((d - 1) + 2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2) - 1)
        (2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2)) *
      Nat.choose ((YoungDiagram.ofPartition μ).rowLen 0 +
        (YoungDiagram.ofPartition μ).rowLen 1 - 2)
        (2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2)) ≤
    Nat.choose ((YoungDiagram.ofPartition μ).rowLen 0)
        (2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2)) *
      Nat.choose ((d - 1) + 2 * (YoungDiagram.ofPartition μ).rowLen 0 +
        (YoungDiagram.ofPartition μ).rowLen 1 - 2)
        (2 * ((YoungDiagram.ofPartition μ).rowLen 1 / 2))) ∨
  (∀ γ : YoungDiagram,
    γ.colLen 0 ≤ d - 1 →
    γ.rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 1 →
    ∃ cert : ProductTypeCert ((YoungDiagram.ofPartition μ).rowLen 0),
      ProductTypeCertValid ((YoungDiagram.ofPartition μ).rowLen 0) (d - 1) γ cert) ∨
  (∃ cert : TableauExitCert n,
    TableauExitStrongValid μ (fun ν => Lieb.partitionDurfeeRank ν < d) cert)

/-- A partition `ν` is a valid good output for a weak exit at Durfee rank `d` if either
`δ(ν) < d` or `ν` dominates upward to a `d`-row core with a strong certificate (in particular,
pure peeling to a raw-passing or width-class-certified `d`-row core). -/
def IsGoodWeakTarget {n : ℕ} (d : ℕ) (ν : Nat.Partition n) : Prop :=
  Lieb.partitionDurfeeRank ν < d ∨
    ∃ κ : Nat.Partition n, IsDurfeeCore d κ ∧ CoreStrongCert d κ ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant ν A).re ≤ (normImmanant κ A).re

/-- Weak certificate for a `d`-row Durfee core `μ`: either a strong certificate (`CoreStrongCert`)
or a valid weak marked-swap tableau exit (`TableauExitWeakValid`) with at least one positive
good output (`IsGoodWeakTarget`). -/
def CoreWeakCert {n : ℕ} (d : ℕ) (μ : Nat.Partition n) : Prop :=
  CoreStrongCert d μ ∨
    ∃ cert : TableauExitCert n, TableauExitWeakValid μ (IsGoodWeakTarget d) cert

/-- Every strongly certified `d`-row Durfee core (`d ≥ 2`) admits a convex upper bound over
partitions of Durfee rank strictly less than `d`. -/
theorem core_convex_exit_of_strongCert {n d : ℕ} (hd : 2 ≤ d) (μ : Nat.Partition n)
    (hcore : IsDurfeeCore d μ) (hcert : CoreStrongCert d μ) :
    ∃ w : Nat.Partition n → ℝ,
      (∀ ν, 0 ≤ w ν) ∧
      (∑ ν, w ν = 1) ∧
      (∀ ν, w ν ≠ 0 → Lieb.partitionDurfeeRank ν < d) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant μ A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 = d := hcore.1
  have hr1 : 1 ≤ d - 1 := by omega
  have hhr : (YoungDiagram.ofPartition μ).colLen 0 = (d - 1) + 1 := by omega
  have hq : (d - 1) + 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
    have := hcore.2 0 (by omega)
    omega
  have hcol_to_durfee : ∀ ν : Nat.Partition n,
      (YoungDiagram.ofPartition ν).colLen 0 ≤ d - 1 → Lieb.partitionDurfeeRank ν < d := by
    intro ν hν
    have hle : Lieb.Durfee.durfeeRank ν ≤ (YoungDiagram.ofPartition ν).colLen 0 :=
      Lieb.Durfee.durfeeRank_le_colLen ν
    change Lieb.Durfee.durfeeRank ν < d
    omega
  rcases hcert with hwide | hbinom | hprod | ⟨cert, htab⟩
  · obtain ⟨w, hw0, hw1, hsupp, hle⟩ :=
      Lieb.sharp_width_drop_immanant_le n μ (by omega) (by rw [hcol]; exact hwide)
    refine ⟨w, hw0, hw1, fun ν hν => ?_, hle⟩
    have hlt := hsupp ν hν
    rw [hcol] at hlt
    exact hcol_to_durfee ν (by omega)
  · obtain ⟨w, hw0, hw1, hsupp, hle⟩ :=
      Lieb.firstRow_height_drop_of_binomial_test n (d - 1) μ hhr hr1 hq hbinom
    exact ⟨w, hw0, hw1, fun ν hν => hcol_to_durfee ν (hsupp ν hν), hle⟩
  · obtain ⟨w, hw0, hw1, hsupp, hle⟩ :=
      Lieb.Durfee.firstRow_height_drop_of_productCerts μ hhr hr1 hq hprod
    exact ⟨w, hw0, hw1, fun ν hν => hcol_to_durfee ν (hsupp ν hν), hle⟩
  · exact Lieb.Durfee.tableauExitStrong_sound htab

/-- Single-rank induction step: if permanental dominance holds at order `n` for all partitions of
Durfee rank `< d` (`d ≥ 2`), and every `d`-row Durfee core of order `n` has a strong certificate,
then permanental dominance holds at order `n` for all partitions of Durfee rank `≤ d`. -/
theorem dominance_step_of_strongCoreCerts {n d : ℕ} (hd : 2 ≤ d)
    (hprev : ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p < d →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ A.permanent.re)
    (hcores : ∀ μ : Nat.Partition n, IsDurfeeCore d μ → CoreStrongCert d μ) :
    ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ d →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ A.permanent.re := by
  intro p hpd A hA
  by_cases hlt : Lieb.partitionDurfeeRank p < d
  · exact hprev p hlt A hA
  · have heq : Lieb.partitionDurfeeRank p = d := by omega
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hr0 : Lieb.Durfee.durfeeRank p = 0 := (Lieb.Durfee.durfeeRank_eq_zero_iff p).2 rfl
      change Lieb.Durfee.durfeeRank p = d at heq
      omega
    obtain ⟨μ, hμ_col, hμ_rows, hμ_ge⟩ := Lieb.Durfee.exists_durfee_core_ge hn p
    have heq' : Lieb.Durfee.durfeeRank p = d := heq
    have hcore : IsDurfeeCore d μ := by
      refine ⟨hμ_col.trans heq', fun i hi => ?_⟩
      have := hμ_rows i (by omega)
      omega
    obtain ⟨w, hw0, hw1, hsupp, hdrop⟩ :=
      core_convex_exit_of_strongCert hd μ hcore (hcores μ hcore)
    calc (normImmanant p A).re
        ≤ (normImmanant μ A).re := hμ_ge A hA
      _ ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
      _ ≤ ∑ ν, w ν * A.permanent.re := by
          refine Finset.sum_le_sum fun ν _ => ?_
          by_cases h0 : w ν = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hprev ν (hsupp ν h0) A hA) (hw0 ν)
      _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Bounded-Durfee-rank reduction from `δ ≤ 7` to any `δ ≤ D`**: if for every rank `8 ≤ d ≤ D`
and every order `n`, every `d`-row Durfee core satisfies `CoreStrongCert d μ`, then permanental
dominance holds for every `n : ℕ`, every partition `p : Nat.Partition n` with `δ(p) ≤ D`, and
every complex Hermitian PSD matrix `A` (in particular for all orders `n < (D + 1)^2`). -/
theorem dominance_of_durfeeRank_le_of_coreCerts (D : ℕ)
    (hcerts : ∀ d, 8 ≤ d → d ≤ D → ∀ n (μ : Nat.Partition n),
      IsDurfeeCore d μ → CoreStrongCert d μ) :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ D →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  have hre : ∀ d, d ≤ D → ∀ n (p : Nat.Partition n), Lieb.partitionDurfeeRank p ≤ d →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ A.permanent.re := by
    intro d
    induction d with
    | zero =>
      intro _ n p hp A hA
      exact (Lieb.Durfee.normImmanant_le_permanent_of_durfeeRank_le_seven n p (by omega) A hA).2.2
    | succ k ih =>
      intro hkD n p hp A hA
      by_cases hk7 : k + 1 ≤ 7
      · exact (Lieb.Durfee.normImmanant_le_permanent_of_durfeeRank_le_seven n p
          (by omega) A hA).2.2
      · have hprev : ∀ q : Nat.Partition n, Lieb.partitionDurfeeRank q < k + 1 →
            ∀ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef →
              (normImmanant q B).re ≤ B.permanent.re := fun q hq B hB =>
          ih (by omega) n q (by omega) B hB
        exact dominance_step_of_strongCoreCerts (d := k + 1) (by omega) hprev
          (hcerts (k + 1) (by omega) hkD n) p hp A hA
  intro n p hp A hA
  have hperim : A.permanent.im = 0 := by
    have h := Lieb.normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [Lieb.normImmanant_indiscrete] at h
  exact ⟨Lieb.normImmanant_im_eq_zero_of_posSemidef p hA, hperim,
    hre D le_rfl n p hp A hA⟩

/-- **Small-order reduction above `D^2` using weak tableau exits**: at any order `n < (D + 2)^2`
where dominance holds for all partitions of Durfee rank `≤ D`, if every `(D + 1)`-row core
satisfies `CoreWeakCert (D + 1) μ`, then permanental dominance holds for EVERY partition of
order `n`. (Applied with `D = 13` and `n ≤ 211 < 15^2 = 225` to the `certificates/d14_orders_196_211/`
archive.) -/
theorem dominance_of_order_of_weakCoreCerts {n D : ℕ} (hD : 1 ≤ D)
    (hn : n < (D + 2) * (D + 2))
    (hprev : ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ D →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ A.permanent.re)
    (hcores : ∀ μ : Nat.Partition n, IsDurfeeCore (D + 1) μ → CoreWeakCert (D + 1) μ) :
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → ∀ p : Nat.Partition n,
      (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
        (normImmanant p A).re ≤ A.permanent.re := by
  intro A hA p
  have hperim : A.permanent.im = 0 := by
    have h := Lieb.normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [Lieb.normImmanant_indiscrete] at h
  refine ⟨Lieb.normImmanant_im_eq_zero_of_posSemidef p hA, hperim, ?_⟩
  -- Pick a partition maximizing `(normImmanant · A).re` over all partitions of `n`.
  have hne : (Finset.univ : Finset (Nat.Partition n)).Nonempty :=
    ⟨Nat.Partition.indiscrete n, Finset.mem_univ _⟩
  obtain ⟨lam, _, hmax_mem⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Nat.Partition n))
      (fun ν => (normImmanant ν A).re) hne
  have hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant lam A).re :=
    fun ν => hmax_mem ν (Finset.mem_univ ν)
  suffices hM : (normImmanant lam A).re ≤ A.permanent.re by
    exact (hmax p).trans hM
  -- Helper: any strongly certified `(D + 1)`-row core satisfies dominance.
  have hstrong_dom : ∀ κ : Nat.Partition n, IsDurfeeCore (D + 1) κ → CoreStrongCert (D + 1) κ →
      (normImmanant κ A).re ≤ A.permanent.re := by
    intro κ hκ_core hκ_cert
    obtain ⟨w, hw0, hw1, hsupp, hdrop⟩ :=
      core_convex_exit_of_strongCert (d := D + 1) (by omega) κ hκ_core hκ_cert
    calc (normImmanant κ A).re
        ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
      _ ≤ ∑ ν, w ν * A.permanent.re := by
          refine Finset.sum_le_sum fun ν _ => ?_
          by_cases h0 : w ν = 0
          · simp [h0]
          · have hlt := hsupp ν h0
            exact mul_le_mul_of_nonneg_left (hprev ν (by omega) A hA) (hw0 ν)
      _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]
  by_cases hleD : Lieb.partitionDurfeeRank lam ≤ D
  · exact hprev lam hleD A hA
  · have hsq : Lieb.Durfee.durfeeRank lam * Lieb.Durfee.durfeeRank lam ≤ n :=
      Lieb.Durfee.durfeeRank_sq_le lam
    have hlam_eq : Lieb.partitionDurfeeRank lam = D + 1 := by
      change Lieb.Durfee.durfeeRank lam = D + 1
      change ¬ (Lieb.Durfee.durfeeRank lam ≤ D) at hleD
      nlinarith
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hr0 : Lieb.Durfee.durfeeRank lam = 0 := (Lieb.Durfee.durfeeRank_eq_zero_iff lam).2 rfl
      change Lieb.Durfee.durfeeRank lam = D + 1 at hlam_eq
      omega
    obtain ⟨μ, hμ_col, hμ_rows, hμ_ge⟩ := Lieb.Durfee.exists_durfee_core_ge hn_pos lam
    have hlam_eq' : Lieb.Durfee.durfeeRank lam = D + 1 := hlam_eq
    have hμ_core : IsDurfeeCore (D + 1) μ := by
      refine ⟨hμ_col.trans hlam_eq', fun i hi => ?_⟩
      have := hμ_rows i (by omega)
      omega
    have hμ_max : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant μ A).re :=
      fun ν => (hmax ν).trans (hμ_ge A hA)
    have hlam_le_μ : (normImmanant lam A).re ≤ (normImmanant μ A).re := hμ_ge A hA
    rcases hcores μ hμ_core with hstrong | ⟨cert, hweak⟩
    · exact hlam_le_μ.trans (hstrong_dom μ hμ_core hstrong)
    · obtain ⟨ν, hν_tgt, hμ_eq_ν⟩ := Lieb.Durfee.tableauExitWeak_sound hweak A hA hμ_max
      rw [hμ_eq_ν] at hlam_le_μ
      rcases hν_tgt with hν_lt | ⟨κ, hκ_core, hκ_cert, hν_le_κ⟩
      · exact hlam_le_μ.trans (hprev ν (by omega) A hA)
      · exact hlam_le_μ.trans ((hν_le_κ A hA).trans (hstrong_dom κ hκ_core hκ_cert))

end Lieb.Durfee
