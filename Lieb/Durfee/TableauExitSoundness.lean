/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Lieb.Frozen.NormImmanant
public import Lieb.Frozen.DurfeeRank
public import Lieb.Basic.ImmanantAPI
public import Lieb.Rep.SchurWeyl
public import Lieb.BoundedBox.WeakPeeling
public import Lieb.Durfee.PurePeeling

/-!
# Soundness of the marked-swap tableau-exit certificate verifier

This module proves the soundness of finite tableau-exit certificates built from:
* horizontal marked Pieri swaps (`horizSwap`),
* vertical marked Pieri swaps (`vertSwap`, the sign twist on the transposed base), and
* pure peeling comparisons (`purePeel`, from `Lieb.Durfee.pure_peeling_immanant_le`).

## Main definitions (`namespace Lieb.Durfee`)

* `Lieb.Durfee.IsHorizRemoval`, `Lieb.Durfee.IsHorizStrip`: horizontal removals and horizontal
  `p`-strips on Young diagrams.
* `Lieb.Durfee.markedSwapScalar`: the exact rational marked-swap scalar `a_ν(J)` from the
  `paper/paper.tex`/`paper/paper.tex`/`paper/paper.tex` determinant formula.
* `Lieb.Durfee.TableauColumn`, `Lieb.Durfee.TableauExitCert`: transparent certificate syntax
  matching the exact rational archives in `paper/paper.tex`.
* `Lieb.Durfee.tableauCertEntry`, `Lieb.Durfee.TableauExitStrongValid`,
  `Lieb.Durfee.TableauExitWeakValid`: exact certificate evaluation (using `sytCount`) and validity
  predicates.

## Main results (`namespace Lieb.Durfee`)

* `Lieb.Durfee.markedSwap_horiz_balance`, `Lieb.Durfee.markedSwap_horiz_psd_nonneg`: balance and
  PSD positivity of horizontal marked swaps.
* `Lieb.Durfee.markedSwap_vert_balance`, `Lieb.Durfee.markedSwap_vert_psd_nonneg`: balance and
  PSD positivity of vertical marked swaps.
* `Lieb.Durfee.tableauExitStrong_sound`: strong exit soundness (convex combination over `target`).
* `Lieb.Durfee.tableauExitWeak_sound`: weak exit soundness for immanant maximizers.
-/

open Equiv Matrix Finset
open scoped ComplexOrder

namespace Lieb
namespace Durfee

/-! ### Section 1: Sign twist, conjugate Specht characters, and `SYT` count -/

section SignTwist

/-- The sign-twist algebra endomorphism on `ℂ[S_n]`, sending `σ` to `sgn(σ) σ`. -/
private noncomputable def signTwist {n : ℕ} :
    MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin n))
    { toFun := fun σ => MonoidAlgebra.single σ ((Perm.sign σ : ℤ) : ℂ)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun σ τ => by
        rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul, Int.cast_mul] }

private theorem signTwist_single {n : ℕ} (σ : Perm (Fin n)) (r : ℂ) :
    signTwist (MonoidAlgebra.single σ r) =
      MonoidAlgebra.single σ (r * ((Perm.sign σ : ℤ) : ℂ)) := by
  rw [show MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℂ) by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, signTwist,
    MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.smul_single]

private theorem coeff_signTwist {n : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin n))) (σ : Perm (Fin n)) :
    (signTwist x).coeff σ = ((Perm.sign σ : ℤ) : ℂ) * x.coeff σ := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, hx, hy, mul_add]
  | single τ r =>
    rw [signTwist_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

private theorem signTwist_invol {n : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    signTwist (signTwist x) = x := by
  ext σ
  rw [coeff_signTwist, coeff_signTwist, ← mul_assoc]
  have hsq : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [hsq, one_mul]

private theorem isSA_signTwist {n : ℕ} {x : MonoidAlgebra ℂ (Perm (Fin n))} (hx : GZ.IsSA x) :
    GZ.IsSA (signTwist x) := by
  intro g
  rw [coeff_signTwist, coeff_signTwist, Perm.sign_inv, star_mul', hx g]
  have hstar : star (((Perm.sign g : ℤ) : ℂ)) = ((Perm.sign g : ℤ) : ℂ) := by simp
  rw [hstar, mul_comm]

private theorem coeff_single_mul_one {n : ℕ} (σ : Perm (Fin n))
    (x : MonoidAlgebra ℂ (Perm (Fin n))) (g : Perm (Fin n)) :
    (MonoidAlgebra.single σ (1 : ℂ) * x).coeff g = x.coeff (σ⁻¹ * g) := by
  classical
  rw [GZ.coeff_mul_fintype]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem coeff_mul_single_one {n : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin n)))
    (σ g : Perm (Fin n)) :
    (x * MonoidAlgebra.single σ (1 : ℂ)).coeff g = x.coeff (g * σ⁻¹) := by
  classical
  rw [GZ.coeff_mul_fintype']
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem hookLength_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookLength μ.transpose (c.2, c.1) = hookLength μ c := by
  simp only [hookLength, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose]
  omega

private theorem prod_hookLength_transpose (μ : YoungDiagram) :
    ∏ c ∈ μ.transpose.cells, hookLength μ.transpose c = ∏ c ∈ μ.cells, hookLength μ c := by
  refine Finset.prod_bij (fun c _ => (c.2, c.1)) ?_ ?_ ?_ ?_
  · intro c hc
    have hc' : c ∈ μ.transpose := (YoungDiagram.mem_cells _).1 hc
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.1 hc')
  · intro a _ b _ h
    exact Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1
  · intro c hc
    refine ⟨(c.2, c.1), ?_, rfl⟩
    have hc' : c ∈ μ := (YoungDiagram.mem_cells _).1 hc
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 hc')
  · intro c _
    exact hookLength_transpose μ (c.2, c.1)

private theorem sytCount_transpose (μ : YoungDiagram) :
    sytCount μ.transpose = sytCount μ := by
  have h1 := sytCount_mul_prod_hookLength μ.transpose
  have h2 := sytCount_mul_prod_hookLength μ
  have hcard : μ.transpose.card = μ.card := by
    rw [YoungDiagram.card, YoungDiagram.card]
    refine Finset.card_bij (fun c _ => (c.2, c.1)) ?_ ?_ ?_
    · intro c hc
      exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.1 ((YoungDiagram.mem_cells _).1 hc))
    · intro a _ b _ h
      exact Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1
    · intro c hc
      refine ⟨(c.2, c.1), ?_, rfl⟩
      exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 ((YoungDiagram.mem_cells _).1 hc))
  rw [prod_hookLength_transpose, hcard, ← h2] at h1
  have hpos : 0 < ∏ c ∈ μ.cells, hookLength μ c :=
    Finset.prod_pos fun _ hc => hookLength_pos hc
  exact Nat.eq_of_mul_eq_mul_right hpos h1

private theorem spechtChar_conjugate_one {n : ℕ} (p : Nat.Partition n) :
    spechtChar p.conjugate 1 = spechtChar p 1 := by
  rw [spechtChar_one_eq_sytCount, spechtChar_one_eq_sytCount]
  have htr : YoungDiagram.ofPartition p.conjugate = (YoungDiagram.ofPartition p).transpose := by
    simp [Nat.Partition.conjugate]
  rw [htr, sytCount_transpose]

private theorem sum_conj_coeff_mul_comm {n : ℕ}
    (x y : MonoidAlgebra ℂ (Perm (Fin n))) (π : Perm (Fin n)) :
    ∑ μ : Perm (Fin n), (x * y).coeff (μ⁻¹ * π⁻¹ * μ) =
      ∑ μ : Perm (Fin n), (y * x).coeff (μ⁻¹ * π⁻¹ * μ) := by
  simp_rw [GZ.coeff_mul_fintype]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : Perm (Fin n) × Perm (Fin n) ≃ Perm (Fin n) × Perm (Fin n) :=
    { toFun := fun p => (p.1 * p.2, p.2⁻¹ * (p.1⁻¹ * π⁻¹ * p.1))
      invFun := fun q => (q.1 * (q.2⁻¹ * (q.1⁻¹ * π⁻¹ * q.1))⁻¹, q.2⁻¹ * (q.1⁻¹ * π⁻¹ * q.1))
      left_inv := fun ⟨μ, h⟩ => by refine Prod.ext ?_ ?_ <;> group
      right_inv := fun ⟨μ', k⟩ => by refine Prod.ext ?_ ?_ <;> group }
  refine Fintype.sum_equiv e _ _ fun ⟨μ, h⟩ => ?_
  change x.coeff h * y.coeff (h⁻¹ * (μ⁻¹ * π⁻¹ * μ)) =
    y.coeff (h⁻¹ * (μ⁻¹ * π⁻¹ * μ)) *
      x.coeff ((h⁻¹ * (μ⁻¹ * π⁻¹ * μ))⁻¹ * ((μ * h)⁻¹ * π⁻¹ * (μ * h)))
  have harg : (h⁻¹ * (μ⁻¹ * π⁻¹ * μ))⁻¹ * ((μ * h)⁻¹ * π⁻¹ * (μ * h)) = h := by group
  rw [harg, mul_comm]

private theorem signTwist_youngSymmetrizer {n : ℕ} (p : Nat.Partition n) :
    ∃ π₀ : Perm (Fin n),
      signTwist (youngSymmetrizer p) =
        MonoidAlgebra.single π₀⁻¹ (1 : ℂ) *
          (YoungTab.rowSym (tabCell p.conjugate) * YoungTab.colAntisym (tabCell p.conjugate)) *
          MonoidAlgebra.single π₀ (1 : ℂ) := by
  let μ := YoungDiagram.ofPartition p
  let μ' := YoungDiagram.ofPartition p.conjugate
  have hμ' : μ' = μ.transpose := by simp [μ, μ', Nat.Partition.conjugate]
  let trCell : μ.cells ≃ μ'.cells :=
    { toFun := fun c => ⟨(c.1.2, c.1.1), by
        rw [hμ']; exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2
          ((YoungDiagram.mem_cells _).1 c.2))⟩
      invFun := fun c => ⟨(c.1.2, c.1.1), by
        have hc : c.1 ∈ μ.transpose := hμ' ▸ (YoungDiagram.mem_cells _).1 c.2
        exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.1 hc)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let π₀ : Perm (Fin n) := (tabCell p).trans (trCell.trans (tabCell p.conjugate).symm)
  have hπ₀ : ∀ i : Fin n, ((tabCell p.conjugate) (π₀ i)).1 = ((tabCell p i).1.2, (tabCell p i).1.1) := by
    intro i; simp [π₀, trCell]
  have hrow_iff : ∀ σ : Perm (Fin n),
      σ ∈ YoungTab.rowStab (tabCell p) ↔ π₀ * σ * π₀⁻¹ ∈ YoungTab.colStab (tabCell p.conjugate) := by
    intro σ
    simp only [YoungTab.mem_rowStab, YoungTab.mem_colStab, YoungTab.rowOf, YoungTab.colOf]
    constructor
    · intro h j
      have hj := h (π₀⁻¹ j)
      have h1 := hπ₀ (σ (π₀⁻¹ j))
      have h2 := hπ₀ (π₀⁻¹ j)
      have hinv : π₀ (π₀⁻¹ j) = j := by simp
      simp only [Perm.mul_apply]
      rw [h1]
      rw [hinv] at h2
      rw [h2]
      exact hj
    · intro h i
      have hi := h (π₀ i)
      have h1 := hπ₀ (σ i)
      have h2 := hπ₀ i
      have hinv : π₀⁻¹ (π₀ i) = i := by simp
      simp only [Perm.mul_apply, hinv] at hi
      rw [h1, h2] at hi
      exact hi
  have hcol_iff : ∀ σ : Perm (Fin n),
      σ ∈ YoungTab.colStab (tabCell p) ↔ π₀ * σ * π₀⁻¹ ∈ YoungTab.rowStab (tabCell p.conjugate) := by
    intro σ
    simp only [YoungTab.mem_rowStab, YoungTab.mem_colStab, YoungTab.rowOf, YoungTab.colOf]
    constructor
    · intro h j
      have hj := h (π₀⁻¹ j)
      have h1 := hπ₀ (σ (π₀⁻¹ j))
      have h2 := hπ₀ (π₀⁻¹ j)
      have hinv : π₀ (π₀⁻¹ j) = j := by simp
      simp only [Perm.mul_apply]
      rw [h1]
      rw [hinv] at h2
      rw [h2]
      exact hj
    · intro h i
      have hi := h (π₀ i)
      have h1 := hπ₀ (σ i)
      have h2 := hπ₀ i
      have hinv : π₀⁻¹ (π₀ i) = i := by simp
      simp only [Perm.mul_apply, hinv] at hi
      rw [h1, h2] at hi
      exact hi
  refine ⟨π₀, ?_⟩
  rw [youngSymmetrizer_eq_ysym, YoungTab.ysym, map_mul]
  have hconj : ∀ (τ : Perm (Fin n)) (r : ℂ),
      MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * MonoidAlgebra.single (π₀ * τ * π₀⁻¹) r *
        MonoidAlgebra.single π₀ (1 : ℂ) = MonoidAlgebra.single τ r := by
    intro τ r
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1; group
  have hb : signTwist (YoungTab.colAntisym (tabCell p)) =
      MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * YoungTab.rowSym (tabCell p.conjugate) *
        MonoidAlgebra.single π₀ (1 : ℂ) := by
    rw [YoungTab.colAntisym, YoungTab.rowSym, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun σ _ => π₀ * σ * π₀⁻¹)
      (fun σ hσ => (hcol_iff σ).1 hσ)
      (fun a _ b _ h => by
        have := congrArg (fun g => π₀⁻¹ * g * π₀) h
        simpa [mul_assoc] using this)
      (fun τ hτ => ⟨π₀⁻¹ * τ * π₀, (hcol_iff _).2 (by simpa [mul_assoc] using hτ), by group⟩)
      (fun σ _ => ?_)
    rw [signTwist_single, hconj]
    have hsq : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [hsq]
  have ha : signTwist (YoungTab.rowSym (tabCell p)) =
      MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * YoungTab.colAntisym (tabCell p.conjugate) *
        MonoidAlgebra.single π₀ (1 : ℂ) := by
    rw [YoungTab.rowSym, YoungTab.colAntisym, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun σ _ => π₀ * σ * π₀⁻¹)
      (fun σ hσ => (hrow_iff σ).1 hσ)
      (fun a _ b _ h => by
        have := congrArg (fun g => π₀⁻¹ * g * π₀) h
        simpa [mul_assoc] using this)
      (fun τ hτ => ⟨π₀⁻¹ * τ * π₀, (hrow_iff _).2 (by simpa [mul_assoc] using hτ), by group⟩)
      (fun σ _ => ?_)
    rw [signTwist_single, one_mul, hconj]
    have hsgn : Perm.sign (π₀ * σ * π₀⁻¹) = Perm.sign σ := by
      rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign π₀), mul_assoc, mul_inv_cancel, mul_one]
    rw [hsgn]
  rw [hb, ha]
  have hmid : MonoidAlgebra.single π₀ (1 : ℂ) * MonoidAlgebra.single π₀⁻¹ (1 : ℂ) = 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]
  calc
    MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * YoungTab.rowSym (tabCell p.conjugate) *
        MonoidAlgebra.single π₀ (1 : ℂ) *
        (MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * YoungTab.colAntisym (tabCell p.conjugate) *
          MonoidAlgebra.single π₀ (1 : ℂ))
      = MonoidAlgebra.single π₀⁻¹ (1 : ℂ) * YoungTab.rowSym (tabCell p.conjugate) *
          (MonoidAlgebra.single π₀ (1 : ℂ) * MonoidAlgebra.single π₀⁻¹ (1 : ℂ)) *
          YoungTab.colAntisym (tabCell p.conjugate) * MonoidAlgebra.single π₀ (1 : ℂ) := by
          simp only [mul_assoc]
    _ = _ := by rw [hmid, mul_one]; simp only [mul_assoc]

/-- The Specht character of the conjugate partition is the sign twist of the Specht character:
`χ^{p'}(σ) = sgn(σ) χ^p(σ)`. -/
public theorem spechtChar_conjugate {n : ℕ} (p : Nat.Partition n) (σ : Perm (Fin n)) :
    spechtChar p.conjugate σ = ((Perm.sign σ : ℤ) : ℂ) * spechtChar p σ := by
  have hk_eq : youngKappa p.conjugate = youngKappa p := by
    rw [youngKappa_eq, youngKappa_eq, spechtChar_conjugate_one]
  have hk_ne : youngKappa p ≠ 0 := by
    rw [youngKappa_eq]
    exact div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) (spechtChar_one_ne_zero' p)
  apply mul_left_cancel₀ hk_ne
  conv_lhs => rw [← hk_eq]
  rw [youngKappa_mul_spechtChar, youngSymmetrizer_eq_ysym, YoungTab.ysym,
    sum_conj_coeff_mul_comm]
  obtain ⟨π₀, hπ₀⟩ := signTwist_youngSymmetrizer p
  have hstep : ∑ μ : Perm (Fin n),
      (YoungTab.rowSym (tabCell p.conjugate) * YoungTab.colAntisym (tabCell p.conjugate)).coeff
        (μ⁻¹ * σ⁻¹ * μ) =
      ∑ μ : Perm (Fin n), (signTwist (youngSymmetrizer p)).coeff (μ⁻¹ * σ⁻¹ * μ) := by
    rw [hπ₀]
    refine Fintype.sum_equiv (Equiv.mulRight π₀) _ _ fun μ => ?_
    simp only [Equiv.coe_mulRight]
    rw [coeff_mul_single_one, coeff_single_mul_one]
    congr 1; group
  rw [hstep]
  have hmul : youngKappa p * (((Perm.sign σ : ℤ) : ℂ) * spechtChar p σ) =
      ((Perm.sign σ : ℤ) : ℂ) * (youngKappa p * spechtChar p σ) := by ring
  rw [hmul, youngKappa_mul_spechtChar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_signTwist]
  have hsgn : Perm.sign (μ⁻¹ * σ⁻¹ * μ) = Perm.sign σ := by
    rw [map_mul, map_mul, Perm.sign_inv, Perm.sign_inv, mul_comm (Perm.sign μ), mul_assoc]
    rcases Int.units_eq_one_or (Perm.sign μ) with h | h <;> simp [h]
  rw [hsgn]

private theorem signTwist_centralIdempotent {n : ℕ} (p : Nat.Partition n) :
    signTwist (centralIdempotent p) = centralIdempotent p.conjugate := by
  rw [centralIdempotent, centralIdempotent, map_smul, map_sum, spechtChar_conjugate_one]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, signTwist_single, one_mul, spechtChar_conjugate, MonoidAlgebra.smul_single,
    MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

private theorem tau_signTwist {n : ℕ} (ν : Nat.Partition n)
    (z : MonoidAlgebra ℂ (Perm (Fin n))) :
    Cone.tau ν (signTwist z) = Cone.tau ν.conjugate z := by
  simp only [Cone.tau, coeff_signTwist, spechtChar_conjugate]
  refine Finset.sum_congr rfl fun σ _ => by ring

/-- Counting standard Young tableaux matches `sytCount`. -/
private theorem card_SYT_eq_sytCount : ∀ {n : ℕ} (μ : YoungDiagram), μ.card = n →
    Fintype.card (Seminormal.SYT n μ) = sytCount μ := by
  intro n
  classical
  induction n with
  | zero =>
    intro μ hμ
    have hbot : μ = ⊥ := eq_bot_of_card_eq_zero hμ
    subst hbot
    have : IsEmpty (⊥ : YoungDiagram).cells :=
      ⟨fun ⟨x, hx⟩ => by simp [YoungDiagram.cells_bot] at hx⟩
    rw [sytCount_bot, Fintype.card_eq_one_iff]
    refine ⟨⟨Equiv.equivOfIsEmpty (Fin 0) (⊥ : YoungDiagram).cells,
      fun i => i.elim0⟩, fun c => ?_⟩
    exact Subtype.ext (Equiv.ext fun i => i.elim0)
  | succ m ih =>
    intro μ hμ
    have hne : μ ≠ ⊥ := fun h => by rw [h, YoungDiagram.card, YoungDiagram.cells_bot] at hμ; simp at hμ
    rw [sytCount_eq_sum hne]
    let f : Seminormal.SYT (m + 1) μ → YoungDiagram := fun c =>
      Seminormal.prefixDiagram c m
    have hf_mem : ∀ c : Seminormal.SYT (m + 1) μ, f c ∈ removableSubdiagrams μ := by
      intro c
      rw [mem_removableSubdiagrams]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, hi⟩ := (Seminormal.mem_prefixDiagram_iff c m x).1 ((YoungDiagram.mem_cells _).2 hx)
        rw [← hi]; exact Seminormal.cellOf_mem c.1 i
      · rw [Seminormal.card_prefixDiagram c (Nat.le_succ m), hμ]
    have hcard_eq : Fintype.card (Seminormal.SYT (m + 1) μ) =
        ∑ ν' ∈ removableSubdiagrams μ,
          (Finset.univ.filter fun c : Seminormal.SYT (m + 1) μ => f c = ν').card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
        (fun c _ => hf_mem c)]
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun ν' hν' => ?_
    obtain ⟨hν'le, hν'card⟩ := (mem_removableSubdiagrams.1 hν')
    have hν'm : ν'.card = m := by omega
    rw [← ih ν' hν'm]
    have hdiff_card : (μ.cells \ ν'.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset (fun x hx => (YoungDiagram.mem_cells _).2 (hν'le ((YoungDiagram.mem_cells _).1 hx))),
        ← YoungDiagram.card, ← YoungDiagram.card, hμ, hν'm]
      omega
    obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.1 hdiff_card
    have hx0_mem : x0 ∈ μ.cells \ ν'.cells := by rw [hx0_eq]; exact Finset.mem_singleton_self x0
    have hx0_μ : x0 ∈ μ := (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx0_mem).1
    have hx0_not_ν' : x0 ∉ ν' := fun h => (Finset.mem_sdiff.1 hx0_mem).2 ((YoungDiagram.mem_cells _).2 h)
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun c hc =>
        let hc' : f c = ν' := (Finset.mem_filter.1 hc).2
        let e : Fin m ≃ ν'.cells :=
          Equiv.ofBijective
            (fun i : Fin m => ⟨Seminormal.cellOf c.1 i.castSucc, by
              rw [← hc']
              exact (Seminormal.mem_prefixDiagram_iff c m _).2 ⟨i.castSucc, i.2, rfl⟩⟩)
            ⟨fun i j hij => by
              have := Seminormal.cellOf_injective c.1 (Subtype.mk.inj hij)
              exact Fin.castSucc_injective m this,
             fun y => by
              have hy : y.1 ∈ (f c).cells := hc'.symm ▸ y.2
              obtain ⟨i, hi, hiy⟩ := (Seminormal.mem_prefixDiagram_iff c m y.1).1 hy
              exact ⟨⟨i.val, hi⟩, Subtype.ext hiy⟩⟩
        (⟨e, fun i j hij => by
          have := c.2 i.castSucc j.castSucc hij
          exact Fin.le_def.2 (Fin.le_def.1 this)⟩ : Seminormal.SYT m ν'))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : f c₁ = ν' := (Finset.mem_filter.1 hc₁).2
      have h2 : f c₂ = ν' := (Finset.mem_filter.1 hc₂).2
      have heq_val : ∀ i : Fin m, Seminormal.cellOf c₁.1 i.castSucc = Seminormal.cellOf c₂.1 i.castSucc := by
        intro i
        exact congrArg (fun (s : Seminormal.SYT m ν') => (s.1 i).1) heq
      have hlast : ∀ c : Seminormal.SYT (m + 1) μ, f c = ν' →
          Seminormal.cellOf c.1 (Fin.last m) = x0 := by
        intro c hfc
        have hnot : Seminormal.cellOf c.1 (Fin.last m) ∉ ν'.cells := by
          rw [← hfc, Seminormal.mem_prefixDiagram_iff]
          rintro ⟨i, hi, hic⟩
          have := Seminormal.cellOf_injective c.1 hic
          rw [Fin.ext_iff] at this
          simp only [Fin.val_last] at this
          omega
        have hmem : Seminormal.cellOf c.1 (Fin.last m) ∈ μ.cells \ ν'.cells :=
          Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 (Seminormal.cellOf_mem c.1 _), hnot⟩
        rw [hx0_eq, Finset.mem_singleton] at hmem
        exact hmem
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change Seminormal.cellOf c₁.1 i = Seminormal.cellOf c₂.1 i
      refine Fin.lastCases ?_ (fun j => heq_val j) i
      rw [hlast c₁ h1, hlast c₂ h2]
    · intro d _
      let g : Fin (m + 1) → μ.cells :=
        Fin.lastCases ⟨x0, (YoungDiagram.mem_cells _).2 hx0_μ⟩
          (fun j => ⟨(d.1 j).1, (YoungDiagram.mem_cells _).2 (hν'le ((YoungDiagram.mem_cells _).1 (d.1 j).2))⟩)
      have hgbij : Function.Bijective g := by
        refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun j' hj => ?_) j
            simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hj
            exact absurd (hj ▸ (YoungDiagram.mem_cells _).1 (d.1 j').2) hx0_not_ν'
          · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j
            · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hj
              exact absurd (hj ▸ (YoungDiagram.mem_cells _).1 (d.1 i').2) hx0_not_ν'
            · simp only [g, Fin.lastCases_castSucc, Subtype.mk.injEq] at hj
              rw [d.1.injective (Subtype.ext hj)]
        · rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card, hμ]
      let e : Seminormal.Fil (m + 1) μ := Equiv.ofBijective g hgbij
      have he_std : Seminormal.IsStd e := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => le_rfl) (fun j' hj => ?_) j
          exfalso
          change (g (Fin.last m)).1 ≤ (g j'.castSucc).1 at hj
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hj
          exact hx0_not_ν' (ν'.isLowerSet hj ((YoungDiagram.mem_cells _).1 (d.1 j').2))
        · refine Fin.lastCases (fun _ => Fin.le_last _) (fun j' hj => ?_) j
          change (g i'.castSucc).1 ≤ (g j'.castSucc).1 at hj
          simp only [g, Fin.lastCases_castSucc] at hj
          exact Fin.castSucc_le_castSucc_iff.2 (d.2 i' j' hj)
      let c : Seminormal.SYT (m + 1) μ := ⟨e, he_std⟩
      have hfc : f c = ν' := by
        ext x
        rw [Seminormal.mem_prefixDiagram_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
          rw [this]
          change (g (⟨i.val, hi⟩ : Fin m).castSucc).1 ∈ ν'.cells
          simp only [g, Fin.lastCases_castSucc]
          exact (d.1 ⟨i.val, hi⟩).2
        · intro hx
          let j := d.1.symm ⟨x, hx⟩
          refine ⟨j.castSucc, j.2, ?_⟩
          change (g j.castSucc).1 = x
          simp [g, j]
      refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfc⟩, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      intro j
      apply Subtype.ext
      change (g j.castSucc).1 = (d.1 j).1
      simp [g]

private theorem tau_eq_trace_repA {n : ℕ} (ν : Nat.Partition n)
    (z : MonoidAlgebra ℂ (Perm (Fin n))) :
    Cone.tau ν z = Matrix.trace (Seminormal.repA n (YoungDiagram.ofPartition ν) z) := by
  rw [Cone.tau, Seminormal.sum_coeff_mul_spechtChar, spechtChar_one_eq_sytCount,
    card_SYT_eq_sytCount _ (YoungDiagram.card_ofPartition ν)]
  have hpos : (sytCount (YoungDiagram.ofPartition ν) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (sytCount_pos _).ne'
  rw [div_self hpos, one_mul]

end SignTwist

/-! ### Section 2: Horizontal removals, horizontal strips, and `markedSwapScalar` -/

section MarkedSwapDef

public section

/-- A finite set of cells `J` is a legal horizontal removal from `β` if `J ⊆ β`, no cell of `β`
lies immediately below any cell of `J`, and `J` is closed rightward inside `β`. Equivalently,
`β \ J` is a Young diagram and `J` has at most one cell per column. -/
@[expose] def IsHorizRemoval (β : YoungDiagram) (J : Finset (ℕ × ℕ)) : Prop :=
  J ⊆ β.cells ∧
  (∀ x ∈ J, (x.1 + 1, x.2) ∉ β.cells) ∧
  (∀ x ∈ J, (x.1, x.2 + 1) ∈ β.cells → (x.1, x.2 + 1) ∈ J)

instance (β : YoungDiagram) (J : Finset (ℕ × ℕ)) : Decidable (IsHorizRemoval β J) := by
  unfold IsHorizRemoval; infer_instance

/-- `ν / β` is a horizontal `p`-strip: `β ⊆ ν`, `|ν \ β| = p`, and `ν \ β` contains no two
cells in the same column. -/
@[expose] def IsHorizStrip (β ν : YoungDiagram) (p : ℕ) : Prop :=
  β.cells ⊆ ν.cells ∧
  (ν.cells \ β.cells).card = p ∧
  (∀ x ∈ ν.cells \ β.cells, (x.1 + 1, x.2) ∉ ν.cells \ β.cells)

instance (β ν : YoungDiagram) (p : ℕ) : Decidable (IsHorizStrip β ν p) := by
  unfold IsHorizStrip; infer_instance

/-- Rational content `col - row` of a cell (identical to `Seminormal.cont`). -/
@[expose] def cellCont (c : ℕ × ℕ) : ℚ := (c.2 : ℚ) - c.1

/-- Integer content `col - row` of a cell. -/
@[expose] def cellContZ (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

/-- The rational Pieri factor `f_X(c)` in `paper/paper.tex`/`paper/paper.tex`/`paper/paper.tex`:
`0` if `X` uses column `c.2`, and `∏_{x ∈ X} (c(x) - c(c) + 1) / (c(x) - c(c))` otherwise. -/
@[expose] def horizStripFactor (X : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℚ :=
  if ∃ x ∈ X, x.2 = c.2 then 0
  else ∏ x ∈ X, ((cellCont x - cellCont c + 1) / (cellCont x - cellCont c))

/-- Cells of `J` sorted by increasing content (breaking ties by row, then column). -/
@[expose] def sortedByContent (J : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((J.image fun c => toLex (cellContZ c, toLex (c.1, c.2))).sort).map
    fun k => ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)

/-- The increasing Vandermonde product `∏_{i < j} (zs[j] - zs[i])`. -/
@[expose] def vandermondeProd (zs : List ℚ) : ℚ :=
  ∏ i : Fin zs.length, ∏ j ∈ Finset.Ioi i, (zs[j] - zs[i])

/-- The `k × k` determinant matrix `M_{i,j} = z_i^j - f_X(c_i) (z_i + 1)^j` in `paper/paper.tex`/`paper/paper.tex`. -/
@[expose] def markedSwapMatrix (X : Finset (ℕ × ℕ)) (cs : List (ℕ × ℕ)) :
    Matrix (Fin cs.length) (Fin cs.length) ℚ :=
  fun i j =>
    (cellCont cs[i]) ^ j.val - horizStripFactor X cs[i] * (cellCont cs[i] + 1) ^ j.val

/-- The exact horizontal marked Pieri swap scalar `a_ν(J)` in `paper/paper.tex`:
`((-1)^k / (C(p, k) Δ(z))) det_{i,j}(z_i^j - f_X(z_i)(z_i + 1)^j)` when `ν / β` is a horizontal
`p`-strip and `J` is a legal horizontal removal of `β` with `1 ≤ |J| ≤ p`, and `0` otherwise. -/
@[expose] def markedSwapScalar (β ν : YoungDiagram) (J : Finset (ℕ × ℕ)) (p : ℕ) : ℚ :=
  if IsHorizStrip β ν p ∧ IsHorizRemoval β J ∧ 1 ≤ J.card ∧ J.card ≤ p then
    let cs := sortedByContent J
    let k := cs.length
    ((-1 : ℚ) ^ k / ((p.choose k : ℚ) * vandermondeProd (cs.map cellCont))) *
      (markedSwapMatrix (ν.cells \ β.cells) cs).det
  else 0

end

/-! ### Section 2b: Structural lemmas for horizontal removals and strips -/

private theorem cellCont_eq_cont (c : ℕ × ℕ) : cellCont c = Seminormal.cont c := rfl
private theorem cellContZ_eq_contZ (c : ℕ × ℕ) : cellContZ c = Seminormal.contZ c := rfl

private theorem cellCont_swap (c : ℕ × ℕ) : cellCont (c.2, c.1) = -cellCont c := by
  simp only [cellCont]; ring

private theorem IsHorizRemoval.col_inj {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) {x y : ℕ × ℕ} (hx : x ∈ J) (hy : y ∈ J) (hc : x.2 = y.2) :
    x = y := by
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exfalso
    have hmem : (x.1 + 1, x.2) ∈ β := β.up_left_mem (by omega) (by omega) ((YoungDiagram.mem_cells _).1 (hJ.1 hy))
    exact hJ.2.1 x hx ((YoungDiagram.mem_cells _).2 hmem)
  · exact Prod.ext h hc
  · exfalso
    have hmem : (y.1 + 1, y.2) ∈ β := β.up_left_mem (by omega) (by omega) ((YoungDiagram.mem_cells _).1 (hJ.1 hx))
    exact hJ.2.1 y hy ((YoungDiagram.mem_cells _).2 hmem)

private theorem IsHorizRemoval.row_anti_of_col_lt {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) {x y : ℕ × ℕ} (hx : x ∈ J) (hy : y ∈ J) (hc : x.2 < y.2) :
    y.1 ≤ x.1 := by
  by_contra hlt
  have hmem : (x.1 + 1, x.2) ∈ β :=
    β.up_left_mem (by omega) (by omega) ((YoungDiagram.mem_cells _).1 (hJ.1 hy))
  exact hJ.2.1 x hx ((YoungDiagram.mem_cells _).2 hmem)

private theorem IsHorizRemoval.contZ_injOn {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) : Set.InjOn cellContZ (J : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · have hrow := hJ.row_anti_of_col_lt hx hy h
    simp only [cellContZ] at heq; omega
  · exact hJ.col_inj hx hy h
  · have hrow := hJ.row_anti_of_col_lt hy hx h
    simp only [cellContZ] at heq; omega

private theorem IsHorizRemoval.cont_injOn {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) : Set.InjOn cellCont (J : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  apply hJ.contZ_injOn hx hy
  simp only [cellCont, cellContZ] at heq ⊢
  exact_mod_cast heq

private def IsHorizRemoval.sdiffDiagram {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) : YoungDiagram where
  cells := β.cells \ J
  isLowerSet := by
    intro x y hyx hx
    have hyx1 : y.1 ≤ x.1 := hyx.1
    have hyx2 : y.2 ≤ x.2 := hyx.2
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx ⊢
    refine ⟨β.isLowerSet hyx hx.1, fun hyJ => hx.2 ?_⟩
    by_cases hr : y.1 < x.1
    · exfalso
      have hmem : (y.1 + 1, y.2) ∈ β := β.up_left_mem (by omega) hyx2 ((YoungDiagram.mem_cells _).1 hx.1)
      exact hJ.2.1 y hyJ ((YoungDiagram.mem_cells _).2 hmem)
    · have hry : y.1 = x.1 := le_antisymm hyx1 (not_lt.1 hr)
      have hwalk : ∀ d, y.2 + d ≤ x.2 → (y.1, y.2 + d) ∈ J := by
        intro d
        induction d with
        | zero => intro _; simpa using hyJ
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hmem : (y.1, y.2 + d + 1) ∈ β :=
            β.up_left_mem (by omega) (by omega) ((YoungDiagram.mem_cells _).1 hx.1)
          exact hJ.2.2 _ hprev ((YoungDiagram.mem_cells _).2 hmem)
      have hx' : x = (y.1, y.2 + (x.2 - y.2)) := Prod.ext hry.symm (by omega)
      rw [hx']
      exact hwalk (x.2 - y.2) (by omega)

private theorem IsHorizRemoval.transpose_noHoriz {β : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) : Seminormal.NoHoriz (J.image Prod.swap) := by
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hx'
  simp only [Prod.swap, Prod.mk.injEq] at hba
  have hab := hJ.col_inj ha hb hba.1.symm
  subst hab; omega

private theorem IsHorizStrip.col_inj {β ν : YoungDiagram} {p : ℕ}
    (hX : IsHorizStrip β ν p) {x y : ℕ × ℕ} (hx : x ∈ ν.cells \ β.cells)
    (hy : y ∈ ν.cells \ β.cells) (hc : x.2 = y.2) : x = y := by
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exfalso
    have hmem : (x.1 + 1, x.2) ∈ ν := ν.up_left_mem (by omega) (by omega)
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy).1)
    have hnot : (x.1 + 1, x.2) ∉ β := fun hβ =>
      (Finset.mem_sdiff.1 hx).2 ((YoungDiagram.mem_cells _).2 (β.up_left_mem (Nat.le_succ _) le_rfl hβ))
    exact hX.2.2 x hx (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hmem,
      fun hβ => hnot ((YoungDiagram.mem_cells _).1 hβ)⟩)
  · exact Prod.ext h hc
  · exfalso
    have hmem : (y.1 + 1, y.2) ∈ ν := ν.up_left_mem (by omega) (by omega)
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1)
    have hnot : (y.1 + 1, y.2) ∉ β := fun hβ =>
      (Finset.mem_sdiff.1 hy).2 ((YoungDiagram.mem_cells _).2 (β.up_left_mem (Nat.le_succ _) le_rfl hβ))
    exact hX.2.2 y hy (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hmem,
      fun hβ => hnot ((YoungDiagram.mem_cells _).1 hβ)⟩)

private theorem IsHorizStrip.transpose_noHoriz {β ν : YoungDiagram} {p : ℕ}
    (hX : IsHorizStrip β ν p) :
    Seminormal.NoHoriz ((ν.cells \ β.cells).image Prod.swap) := by
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hx'
  simp only [Prod.swap, Prod.mk.injEq] at hba
  have hab := hX.col_inj ha hb hba.1.symm
  subst hab; omega

private theorem IsHorizStrip.iff_transpose_noHoriz {β ν : YoungDiagram} {p : ℕ} :
    IsHorizStrip β ν p ↔
      β.transpose.cells ⊆ ν.transpose.cells ∧
      (ν.transpose.cells \ β.transpose.cells).card = p ∧
      Seminormal.NoHoriz (ν.transpose.cells \ β.transpose.cells) := by
  have htr_cells : ∀ D : YoungDiagram, D.transpose.cells = D.cells.image Prod.swap := by
    intro D
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Finset.mem_image, Prod.swap,
      Prod.mk.injEq]
    exact ⟨fun h => ⟨(j, i), h, rfl, rfl⟩, fun ⟨⟨a, b⟩, hab, h1, h2⟩ => by subst h1; subst h2; exact hab⟩
  have htr_sdiff : ν.transpose.cells \ β.transpose.cells = (ν.cells \ β.cells).image Prod.swap := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, htr_cells, Finset.mem_image, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ha, rfl, rfl⟩, hnot⟩
      exact ⟨(a, b), ⟨ha, fun hb => hnot ⟨(a, b), hb, rfl, rfl⟩⟩, rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨⟨(a, b), ha, rfl, rfl⟩, fun ⟨⟨c, d⟩, hc, h1, h2⟩ => by subst h1; subst h2; exact hb hc⟩
  rw [htr_sdiff, Finset.card_image_of_injective _ Prod.swap_injective]
  constructor
  · intro h
    refine ⟨?_, h.2.1, h.transpose_noHoriz⟩
    rw [htr_cells β, htr_cells ν]
    exact Finset.image_subset_image h.1
  · rintro ⟨hsub, hcard, hnh⟩
    refine ⟨?_, hcard, ?_⟩
    · intro x hx
      have : x.swap ∈ ν.transpose.cells := hsub (by rw [htr_cells]; exact Finset.mem_image_of_mem _ hx)
      rw [htr_cells] at this
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [Prod.swap_injective hyx] at hy
    · intro x hx hx'
      exact hnh x.swap (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')

private theorem IsHorizRemoval.contZ_ne_of_col_unused {β ν : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J)
    {z x : ℕ × ℕ} (hz : z ∈ J) (hx : x ∈ ν.cells \ β.cells)
    (hcol : ∀ y ∈ ν.cells \ β.cells, y.2 ≠ z.2) :
    cellContZ x ≠ cellContZ z := by
  intro heq
  simp only [cellContZ] at heq
  rcases lt_trichotomy x.2 z.2 with h | h | h
  · have hxr : x.1 < z.1 := by omega
    have hmem : x ∈ β := β.up_left_mem hxr.le h.le ((YoungDiagram.mem_cells _).1 (hJ.1 hz))
    exact (Finset.mem_sdiff.1 hx).2 ((YoungDiagram.mem_cells _).2 hmem)
  · exact hcol x hx h
  · have hxr : z.1 < x.1 := by omega
    have hmem : (z.1 + 1, z.2) ∈ ν := ν.up_left_mem (by omega) h.le
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1)
    have hnot : (z.1 + 1, z.2) ∉ β.cells := hJ.2.1 z hz
    exact hcol (z.1 + 1, z.2) (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hmem, hnot⟩) rfl

private theorem IsHorizRemoval.union_transpose_noHoriz_iff {β ν : YoungDiagram}
    {J : Finset (ℕ × ℕ)} {p : ℕ} (hJ : IsHorizRemoval β J) (hX : IsHorizStrip β ν p) :
    Seminormal.NoHoriz (J.image Prod.swap ∪ (ν.cells \ β.cells).image Prod.swap) ↔
      ∀ z ∈ J, ∀ x ∈ ν.cells \ β.cells, x.2 ≠ z.2 := by
  constructor
  · intro hnh z hz x hx hcol
    have hzr : z.1 < x.1 := by
      by_contra hle
      have hmem : x ∈ β := β.up_left_mem (by omega) (by omega) ((YoungDiagram.mem_cells _).1 (hJ.1 hz))
      exact (Finset.mem_sdiff.1 hx).2 ((YoungDiagram.mem_cells _).2 hmem)
    have hbelow_ν : (z.1 + 1, z.2) ∈ ν := ν.up_left_mem (by omega) (by omega)
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1)
    have hbelow_X : (z.1 + 1, z.2) ∈ ν.cells \ β.cells :=
      Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbelow_ν, hJ.2.1 z hz⟩
    exact hnh z.swap (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbelow_X))
  · intro hcol a ha ha'
    rcases Finset.mem_union.1 ha with h1 | h1 <;> rcases Finset.mem_union.1 ha' with h2 | h2
    · exact hJ.transpose_noHoriz a h1 h2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 h2
      simp only [Prod.swap, Prod.mk.injEq] at hxa
      exact hcol z hz x hx hxa.1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 h2
      simp only [Prod.swap, Prod.mk.injEq] at hza
      exact hcol z hz x hx hza.1.symm
    · exact hX.transpose_noHoriz a h1 h2

private theorem mem_sortedByContent {J : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ sortedByContent J ↔ c ∈ J := by
  simp only [sortedByContent, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hc; exact ⟨toLex (cellContZ c, toLex (c.1, c.2)), ⟨c, hc, rfl⟩, by simp⟩

private theorem length_sortedByContent (J : Finset (ℕ × ℕ)) :
    (sortedByContent J).length = J.card := by
  rw [sortedByContent, List.length_map, Finset.length_sort, Finset.card_image_of_injective]
  intro a b h
  simp only [toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.2.2

private theorem pairwise_sortedByContent {J : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn cellContZ (J : Set (ℕ × ℕ))) :
    (sortedByContent J).Pairwise (fun x y => cellCont x < cellCont y) := by
  set L := (J.image fun c => toLex (cellContZ c, toLex (c.1, c.2))).sort
  have hs : L.Pairwise (· < ·) := List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)
  rw [sortedByContent, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlt : L[i] < L[j] := List.pairwise_iff_getElem.1 hs i j hi hj hij
  obtain ⟨a, ha, haL⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 (List.getElem_mem hi))
  obtain ⟨b, hb, hbL⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 (List.getElem_mem hj))
  rw [← haL, ← hbL] at hlt ⊢
  simp only [ofLex_toLex]
  have hlt' : cellContZ a < cellContZ b := by
    rcases Prod.Lex.lt_iff.1 hlt with h | ⟨heq, h2⟩
    · exact h
    · exfalso
      have hab : a = b := hinj ha hb heq
      subst hab
      exact lt_irrefl _ h2
  simp only [cellCont, cellContZ] at hlt' ⊢
  exact_mod_cast hlt'

private theorem nodup_sortedByContent {J : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn cellContZ (J : Set (ℕ × ℕ))) :
    (sortedByContent J).Nodup :=
  (pairwise_sortedByContent hinj).imp fun h heq => by subst heq; exact lt_irrefl _ h

private theorem toFinset_sortedByContent (J : Finset (ℕ × ℕ)) :
    (sortedByContent J).toFinset = J := by
  ext c; rw [List.mem_toFinset, mem_sortedByContent]

end MarkedSwapDef

/-! ### Section 3: Slice weight algebra, subset-sum inversion, and determinant expansion -/

section SliceAlgebra

/-- The slice weight `w(K, J) = ∏_{u ∈ J \ K, v ∈ K} (1 + 1 / (c(v) - c(u)))` in `paper/paper.tex`/`paper/paper.tex`. -/
private def sliceWeight (K J : Finset (ℕ × ℕ)) : ℚ :=
  ∏ u ∈ J \ K, ∏ v ∈ K, (1 + (cellCont v - cellCont u)⁻¹)

/-- Lagrange interpolation identity over `ℚ`: for distinct `y_r`,
`∑_{r ∈ S} ∏_{j ∈ S \ {r}} (1 - 1 / (y_r - y_j)) = |S|`. -/
private theorem sum_lagrange_one_sub_inv {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (y : ι → ℚ) (hy : Set.InjOn y S) :
    ∑ r ∈ S, ∏ j ∈ S.erase r, (1 - (y r - y j)⁻¹) = (S.card : ℚ) := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.1 hS]; simp
  let P : Polynomial ℚ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (y j))
  let P1 : Polynomial ℚ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (y j + 1))
  let Q : Polynomial ℚ := P - P1
  have hP_deg : P.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ fun j _ => Polynomial.X_sub_C_ne_zero _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP1_deg : P1.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ fun j _ => Polynomial.X_sub_C_ne_zero _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hP1_monic : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hP_coeff : P.coeff (S.card - 1) = - ∑ j ∈ S, y j := by
    have h := Polynomial.prod_X_sub_C_nextCoeff (s := S) y
    change P.nextCoeff = - ∑ j ∈ S, y j at h
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hP_deg] at h
    exact h
  have hP1_coeff : P1.coeff (S.card - 1) = - ∑ j ∈ S, (y j + 1) := by
    have h := Polynomial.prod_X_sub_C_nextCoeff (s := S) (fun j => y j + 1)
    change P1.nextCoeff = - ∑ j ∈ S, (y j + 1) at h
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hP1_deg] at h
    exact h
  have hQ_top : Q.coeff S.card = 0 := by
    simp only [Q, Polynomial.coeff_sub]
    have h1 : P.coeff S.card = 1 := hP_deg ▸ hP_monic.coeff_natDegree
    have h2 : P1.coeff S.card = 1 := hP1_deg ▸ hP1_monic.coeff_natDegree
    rw [h1, h2, sub_self]
  have hQ_deg : Q.degree < S.card := by
    have hle : Q.degree ≤ (S.card : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_sub_le P P1) (max_le ?_ ?_)
      · rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      · rw [Polynomial.degree_eq_natDegree hP1_monic.ne_zero, hP1_deg]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : Q.coeff S.card ≠ 0 := by
      rw [← Polynomial.natDegree_eq_of_degree_eq_some heq]
      exact Polynomial.leadingCoeff_ne_zero.2 fun h0 => by
        rw [h0, Polynomial.degree_zero] at heq; exact WithBot.bot_ne_coe heq
    exact hne hQ_top
  have hQ_next : Q.coeff (S.card - 1) = (S.card : ℚ) := by
    rw [Polynomial.coeff_sub, hP_coeff, hP1_coeff, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  have hlag := Lagrange.coeff_eq_sum hy hQ_deg
  rw [hQ_next] at hlag
  rw [hlag]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hPr : P.eval (y r) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hr (by simp)
  have hP1r : P1.eval (y r) = - ∏ j ∈ S.erase r, (y r - y j - 1) := by
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ hr]
    have hself : Polynomial.eval (y r) (Polynomial.X - Polynomial.C (y r + 1)) = -1 := by simp
    rw [hself, neg_one_mul, neg_inj]
    refine Finset.prod_congr rfl fun j _ => by simp; ring
  have hQr : Q.eval (y r) = ∏ j ∈ S.erase r, (y r - y j - 1) := by
    simp only [Q, Polynomial.eval_sub, hPr, hP1r, zero_sub, neg_neg]
  rw [hQr, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : y r - y j ≠ 0 := sub_ne_zero.2 fun h =>
    (Finset.ne_of_mem_erase hj).symm (hy hr (Finset.mem_of_mem_erase hj) h)
  field_simp [hne]

/-- The permutation sum `∑_{σ : Fin |S| ≃ S} ∏_{i < j} (1 - 1 / (y(σ j) - y(σ i))) = |S|!`. -/
private theorem sum_Lvert_perm {ι : Type*} [DecidableEq ι] :
    ∀ (m : ℕ) (S : Finset ι) (_hm : S.card = m) (y : ι → ℚ), Set.InjOn y S →
      ∑ σ : Fin m ≃ S,
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - (y (σ j) - y (σ i))⁻¹) = (m.factorial : ℚ)
  | 0, S, hm, y, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.1 hm
    subst hS
    have : Unique (Fin 0 ≃ (∅ : Finset ι)) :=
      { default := Equiv.equivOfIsEmpty (Fin 0) (∅ : Finset ι)
        uniq := fun e => by ext i; exact i.elim0 }
    simp
  | m + 1, S, hm, y, hy => by
    let lastVal : (Fin (m + 1) ≃ S) → S := fun σ => σ (Fin.last m)
    rw [← Finset.sum_fiberwise_of_maps_to (g := lastVal) (t := S.attach) (fun _ _ => Finset.mem_attach _ _)]
    have hfiber : ∀ r : S,
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin (m + 1) ≃ S => lastVal σ = r),
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (1 - (y (σ j) - y (σ i))⁻¹) =
        (m.factorial : ℚ) * ∏ j ∈ S.erase r.1, (1 - (y r.1 - y j)⁻¹) := by
      intro r
      have hcard_erase : (S.erase r.1).card = m := by rw [Finset.card_erase_of_mem r.2, hm]; omega
      have hIH := sum_Lvert_perm m (S.erase r.1) hcard_erase y
        (hy.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      rw [← hIH, Finset.sum_mul]
      refine Finset.sum_bij
        (fun σ hσ =>
          let hlast : σ (Fin.last m) = r := (Finset.mem_filter.1 hσ).2
          Equiv.ofBijective
            (fun i : Fin m => ⟨(σ i.castSucc).1, Finset.mem_erase.2 ⟨fun heq => by
              have : σ i.castSucc = σ (Fin.last m) := Subtype.ext (heq.trans (congrArg Subtype.val hlast).symm)
              exact Fin.castSucc_ne_last i (σ.injective this), (σ i.castSucc).2⟩⟩)
            ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => by
              have : σ i.castSucc = σ j.castSucc := Subtype.ext (Subtype.mk.inj hij)
              exact Fin.castSucc_injective m (σ.injective this),
              by rw [Fintype.card_fin, Fintype.card_coe, hcard_erase]⟩))
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_ ?_
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have h1 : σ₁ (Fin.last m) = r := (Finset.mem_filter.1 hσ₁).2
        have h2 : σ₂ (Fin.last m) = r := (Finset.mem_filter.1 hσ₂).2
        apply Equiv.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [h1, h2]
        · exact Subtype.ext (congrArg (fun (e : Fin m ≃ S.erase r.1) => (e j).1) heq)
      · intro τ _
        let g : Fin (m + 1) → S :=
          Fin.lastCases r (fun j => ⟨(τ j).1, Finset.mem_of_mem_erase (τ j).2⟩)
        have hgbij : Function.Bijective g := by
          refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩
          intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun j' hj => ?_) j
            simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hj
            exact absurd (congrArg Subtype.val hj).symm (Finset.ne_of_mem_erase (τ j').2)
          · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j
            · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hj
              exact absurd (congrArg Subtype.val hj) (Finset.ne_of_mem_erase (τ i').2)
            · simp only [g, Fin.lastCases_castSucc, Subtype.mk.injEq] at hj
              exact congrArg Fin.castSucc (τ.injective (Subtype.ext hj))
        refine ⟨Equiv.ofBijective g hgbij, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [lastVal, g]⟩, ?_⟩
        ext j
        change (g j.castSucc).1 = (τ j).1
        simp [g]
      · intro σ hσ
        have hlast : σ (Fin.last m) = r := (Finset.mem_filter.1 hσ).2
        rw [Fin.prod_univ_castSucc]
        have hlast_Ioi : Finset.Ioi (Fin.last m) = ∅ := by
          ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last j
        rw [hlast_Ioi, Finset.prod_empty, mul_one]
        have hsplit : ∀ i : Fin m,
            ∏ j ∈ Finset.Ioi i.castSucc, (1 - (y (σ j) - y (σ i.castSucc))⁻¹) =
              (∏ j ∈ Finset.Ioi i, (1 - (y (σ j.castSucc) - y (σ i.castSucc))⁻¹)) *
                (1 - (y r.1 - y (σ i.castSucc))⁻¹) := by
          intro i
          have hIoi : Finset.Ioi i.castSucc = insert (Fin.last m) ((Finset.Ioi i).image Fin.castSucc) := by
            ext j
            simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp [Fin.castSucc_lt_last]
            · simp [Fin.castSucc_lt_castSucc_iff]
          have hnot : Fin.last m ∉ (Finset.Ioi i).image Fin.castSucc := by
            simp
          rw [hIoi, Finset.prod_insert hnot, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective m h),
            hlast, mul_comm]
        simp_rw [hsplit, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun i _ => (σ i.castSucc).1)
          (fun i _ => Finset.mem_erase.2 ⟨fun heq => Fin.castSucc_ne_last i
            (σ.injective (Subtype.ext (heq.trans (congrArg Subtype.val hlast).symm))), (σ i.castSucc).2⟩)
          (fun i _ j _ hij => Fin.castSucc_injective m (σ.injective (Subtype.ext hij)))
          (fun x hx => by
            let i := σ.symm ⟨x, Finset.mem_of_mem_erase hx⟩
            have hne : i ≠ Fin.last m := fun h => by
              have : (σ i).1 = r.1 := by rw [h, hlast]
              simp only [i, Equiv.apply_symm_apply] at this
              exact Finset.ne_of_mem_erase hx this
            have hi_lt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) (fun h => hne (Fin.ext h))
            refine ⟨⟨i.val, hi_lt⟩, Finset.mem_univ _, ?_⟩
            have hcast : (⟨i.val, hi_lt⟩ : Fin m).castSucc = i := Fin.ext rfl
            rw [hcast]
            exact congrArg Subtype.val (Equiv.apply_symm_apply σ ⟨x, Finset.mem_of_mem_erase hx⟩))
          (fun _ _ => rfl)
    rw [Finset.sum_congr rfl fun r _ => hfiber r, ← Finset.mul_sum]
    have hsum_att : ∑ r ∈ S.attach, ∏ j ∈ S.erase r.1, (1 - (y r.1 - y j)⁻¹) = (S.card : ℚ) := by
      rw [← sum_lagrange_one_sub_inv S y hy]
      exact Finset.sum_attach S (fun r => ∏ j ∈ S.erase r, (1 - (y r - y j)⁻¹))
    rw [hsum_att, hm, Nat.factorial_succ]
    push_cast
    ring

/-- Sum of `sliceWeight L U` over all `t`-subsets `L ⊆ U` equals `C(|U|, t)`. -/
private theorem sum_sliceWeight_card {U : Finset (ℕ × ℕ)} (hU : Set.InjOn cellCont (U : Set (ℕ × ℕ)))
    {t : ℕ} (ht : t ≤ U.card) :
    ∑ L ∈ U.powersetCard t, sliceWeight L U = (U.card.choose t : ℚ) := by
  set m := U.card with hm
  have hperm := sum_Lvert_perm m U rfl (fun c => -cellCont c) (fun a ha b hb h => hU ha hb (neg_inj.1 h))
  let lastSet : (Fin m ≃ U) → Finset (ℕ × ℕ) := fun σ =>
    (Finset.univ.filter fun i : Fin m => m - t ≤ i.val).image (fun i => (σ i).1)
  have hlast_mem : ∀ σ : Fin m ≃ U, lastSet σ ∈ U.powersetCard t := by
    intro σ
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx; exact (σ i).2
    · rw [Finset.card_image_of_injective _ (fun a b h => σ.injective (Subtype.ext h))]
      have hf : (Finset.univ.filter fun i : Fin m => m - t ≤ i.val) =
          (Finset.Ico (m - t) m).attachFin (fun x hx => (Finset.mem_Ico.1 hx).2) := by
        ext i; simp [Finset.mem_Ico]
      rw [hf, Finset.card_attachFin, Nat.card_Ico]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := lastSet) (t := U.powersetCard t)
    (fun σ _ => hlast_mem σ)] at hperm
  have hfiber : ∀ L ∈ U.powersetCard t,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m ≃ U => lastSet σ = L),
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - ((-cellCont (σ j)) - (-cellCont (σ i)))⁻¹) =
      ((m - t).factorial : ℚ) * (t.factorial : ℚ) * sliceWeight L U := by
    intro L hL
    obtain ⟨hLU, hLt⟩ := Finset.mem_powersetCard.1 hL
    have hUL_card : (U \ L).card = m - t := by rw [Finset.card_sdiff_of_subset hLU, hm, hLt]
    have hP1 := sum_Lvert_perm (m - t) (U \ L) hUL_card (fun c => -cellCont c)
      (fun a ha b hb h => hU (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1 (neg_inj.1 h))
    have hP2 := sum_Lvert_perm t L hLt (fun c => -cellCont c)
      (fun a ha b hb h => hU (hLU ha) (hLU hb) (neg_inj.1 h))
    rw [← hP1, ← hP2, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    have hmt : m - t + t = m := by omega
    refine Finset.sum_bij
      (fun σ hσ =>
        have hLσ : lastSet σ = L := (Finset.mem_filter.1 hσ).2
        (Equiv.ofBijective
          (fun i : Fin (m - t) => ⟨(σ ⟨i.val, by omega⟩).1, Finset.mem_sdiff.2 ⟨(σ _).2, fun hmL => by
            have hmL' : (σ ⟨i.val, by omega⟩).1 ∈ lastSet σ := hLσ.symm ▸ hmL
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmL'
            have := σ.injective (Subtype.ext hji)
            have hj' := (Finset.mem_filter.1 hj).2
            rw [Fin.ext_iff] at this; simp at this; omega⟩⟩)
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => by
            have := σ.injective (Subtype.ext (Subtype.mk.inj hij))
            exact Fin.ext (Fin.mk.inj this),
            by rw [Fintype.card_fin, Fintype.card_coe, hUL_card]⟩),
         Equiv.ofBijective
          (fun i : Fin t => ⟨(σ ⟨m - t + i.val, by omega⟩).1, by
            have hm : (σ ⟨m - t + i.val, by omega⟩).1 ∈ lastSet σ :=
              Finset.mem_image.2 ⟨⟨m - t + i.val, by omega⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩
            exact hLσ ▸ hm⟩)
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => by
            have := σ.injective (Subtype.ext (Subtype.mk.inj hij))
            have hval := Fin.mk.inj this
            exact Fin.ext (by omega),
            by rw [Fintype.card_fin, Fintype.card_coe, hLt]⟩)))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      apply Equiv.ext
      intro i
      by_cases hi : i.val < m - t
      · exact Subtype.ext (congrArg (fun (e : Fin (m - t) ≃ (U \ L : Finset _)) => (e ⟨i.val, hi⟩).1) h1)
      · have hhi : i = ⟨m - t + (i.val - (m - t)), by omega⟩ := Fin.ext (by simp; omega)
        rw [hhi]
        exact Subtype.ext (congrArg (fun (e : Fin t ≃ L) => (e ⟨i.val - (m - t), by omega⟩).1) h2)
    · rintro ⟨τ₁, τ₂⟩ _
      let g : Fin m → U := fun i =>
        if hi : i.val < m - t then ⟨(τ₁ ⟨i.val, hi⟩).1, (Finset.mem_sdiff.1 (τ₁ _).2).1⟩
        else ⟨(τ₂ ⟨i.val - (m - t), by omega⟩).1, hLU (τ₂ _).2⟩
      have hgbij : Function.Bijective g := by
        refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩
        intro i j hij
        by_cases hi : i.val < m - t <;> by_cases hj : j.val < m - t
        · simp only [g, hi, hj, dite_true, Subtype.mk.injEq] at hij
          have := τ₁.injective (Subtype.ext hij)
          exact Fin.ext (Fin.mk.inj this)
        · simp only [g, hi, hj, dite_true, dite_false, Subtype.mk.injEq] at hij
          exact absurd (hij ▸ (τ₂ _).2) (Finset.mem_sdiff.1 (τ₁ _).2).2
        · simp only [g, hi, hj, dite_true, dite_false, Subtype.mk.injEq] at hij
          exact absurd (hij.symm ▸ (τ₂ _).2) (Finset.mem_sdiff.1 (τ₁ _).2).2
        · simp only [g, hi, hj, dite_false, Subtype.mk.injEq] at hij
          have h1 : (⟨i.val - (m - t), by omega⟩ : Fin t) = ⟨j.val - (m - t), by omega⟩ :=
            τ₂.injective (Subtype.ext hij)
          have h2 := congrArg Fin.val h1
          simp at h2; exact Fin.ext (by omega)
      let σ : Fin m ≃ U := Equiv.ofBijective g hgbij
      have hLσ : lastSet σ = L := by
        ext x
        simp only [lastSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          change (g i).1 ∈ L
          simp only [g, show ¬(i.val < m - t) by omega, dite_false]
          exact (τ₂ _).2
        · intro hx
          let j := τ₂.symm ⟨x, hx⟩
          refine ⟨⟨m - t + j.val, by omega⟩, by simp, ?_⟩
          change (g ⟨m - t + j.val, by omega⟩).1 = x
          simp only [g, show ¬(m - t + j.val < m - t) by omega, dite_false]
          have : (⟨m - t + j.val - (m - t), by omega⟩ : Fin t) = j := Fin.ext (by simp)
          rw [this]; simp [j]
      refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hLσ⟩, Prod.ext ?_ ?_⟩
      · apply Equiv.ext; intro i; apply Subtype.ext
        change (g ⟨i.val, by omega⟩).1 = (τ₁ i).1; simp [g, i.2]
      · apply Equiv.ext; intro i; apply Subtype.ext
        change (g ⟨m - t + i.val, by omega⟩).1 = (τ₂ i).1
        simp only [g, show ¬(m - t + i.val < m - t) by omega, dite_false]
        congr 2; ext; simp
    · intro σ hσ
      have hLσ : lastSet σ = L := (Finset.mem_filter.1 hσ).2
      let hcast : Fin m ≃ Fin (m - t) ⊕ Fin t :=
        (finCongr hmt.symm).trans finSumFinEquiv.symm
      rw [Fintype.prod_equiv hcast _ (fun x => ∏ j ∈ Finset.Ioi (hcast.symm x),
        (1 - ((-cellCont (σ j)) - (-cellCont (σ (hcast.symm x))))⁻¹)) (fun i => by simp),
        Fintype.prod_sum_type]
      have hleft : ∀ i : Fin (m - t),
          ∏ j ∈ Finset.Ioi (hcast.symm (Sum.inl i)),
            (1 - ((-cellCont (σ j)) - (-cellCont (σ (hcast.symm (Sum.inl i)))))⁻¹) =
          (∏ j ∈ Finset.Ioi i,
            (1 - ((-cellCont (σ ⟨j.val, by omega⟩)) - (-cellCont (σ ⟨i.val, by omega⟩)))⁻¹)) *
          (∏ j : Fin t,
            (1 + (cellCont (σ ⟨m - t + j.val, by omega⟩) - cellCont (σ ⟨i.val, by omega⟩))⁻¹)) := by
        intro i
        have hi_eq : hcast.symm (Sum.inl i) = ⟨i.val, by omega⟩ := by ext; simp [hcast]
        rw [hi_eq]
        have hIoi_split : Finset.Ioi (⟨i.val, by omega⟩ : Fin m) =
            ((Finset.Ioi i).image fun j : Fin (m - t) => (⟨j.val, by omega⟩ : Fin m)) ∪
            (Finset.univ.image fun j : Fin t => (⟨m - t + j.val, by omega⟩ : Fin m)) := by
          ext x
          simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Fin.lt_def]
          constructor
          · intro hx
            by_cases hxm : x.val < m - t
            · exact Or.inl ⟨⟨x.val, hxm⟩, hx, Fin.ext rfl⟩
            · exact Or.inr ⟨⟨x.val - (m - t), by omega⟩, Fin.ext (by simp; omega)⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, rfl⟩)
            · exact hj
            · simp only; omega
        have hdisj : Disjoint
            ((Finset.Ioi i).image fun j : Fin (m - t) => (⟨j.val, by omega⟩ : Fin m))
            (Finset.univ.image fun j : Fin t => (⟨m - t + j.val, by omega⟩ : Fin m)) := by
          rw [Finset.disjoint_left]
          rintro x h1 h2
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.1 h2
          have := congrArg Fin.val hj2; simp at this; omega
        rw [hIoi_split, Finset.prod_union hdisj,
          Finset.prod_image (g := fun j : Fin (m - t) => (⟨j.val, by omega⟩ : Fin m))
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h)),
          Finset.prod_image (g := fun j : Fin t => (⟨m - t + j.val, by omega⟩ : Fin m))
            (fun a _ b _ h => Fin.ext (by have := Fin.mk.inj h; omega))]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hneg : -cellCont (σ ⟨m - t + j.val, by omega⟩).1 - -cellCont (σ ⟨i.val, by omega⟩).1 =
            -(cellCont (σ ⟨m - t + j.val, by omega⟩).1 - cellCont (σ ⟨i.val, by omega⟩).1) := by ring
        rw [hneg, inv_neg, sub_neg_eq_add]
      have hright : ∀ i : Fin t,
          ∏ j ∈ Finset.Ioi (hcast.symm (Sum.inr i)),
            (1 - ((-cellCont (σ j)) - (-cellCont (σ (hcast.symm (Sum.inr i)))))⁻¹) =
          ∏ j ∈ Finset.Ioi i,
            (1 - ((-cellCont (σ ⟨m - t + j.val, by omega⟩)) - (-cellCont (σ ⟨m - t + i.val, by omega⟩)))⁻¹) := by
        intro i
        have hi_eq : hcast.symm (Sum.inr i) = ⟨m - t + i.val, by omega⟩ := by ext; simp [hcast]
        rw [hi_eq]
        have hIoi_eq : Finset.Ioi (⟨m - t + i.val, by omega⟩ : Fin m) =
            (Finset.Ioi i).image fun j : Fin t => (⟨m - t + j.val, by omega⟩ : Fin m) := by
          ext x
          simp only [Finset.mem_Ioi, Finset.mem_image, Fin.lt_def]
          constructor
          · intro hx
            exact ⟨⟨x.val - (m - t), by omega⟩, by simp; omega, Fin.ext (by simp; omega)⟩
          · rintro ⟨j, hj, rfl⟩; simp; omega
        rw [hIoi_eq, Finset.prod_image (fun a _ b _ h => by have := congrArg Fin.val h; simp at this; exact Fin.ext this)]
      simp_rw [hleft, hright, Finset.prod_mul_distrib]
      have hcross : ∏ i : Fin (m - t), ∏ j : Fin t,
          (1 + (cellCont (σ ⟨m - t + j.val, by omega⟩) - cellCont (σ ⟨i.val, by omega⟩))⁻¹) =
          sliceWeight L U := by
        rw [sliceWeight]
        refine Finset.prod_bij (fun i _ => (σ ⟨i.val, by omega⟩).1)
          (fun i _ => Finset.mem_sdiff.2 ⟨(σ _).2, fun hmL => by
            have hmL' : (σ ⟨i.val, by omega⟩).1 ∈ lastSet σ := hLσ.symm ▸ hmL
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmL'
            have := congrArg Fin.val (σ.injective (Subtype.ext hji))
            have hj' := (Finset.mem_filter.1 hj).2
            simp at this; omega⟩)
          (fun i _ j _ h => Fin.ext (Fin.mk.inj (σ.injective (Subtype.ext h))))
          (fun x hx => by
            let i := σ.symm ⟨x, (Finset.mem_sdiff.1 hx).1⟩
            have hi : i.val < m - t := by
              by_contra hge
              apply (Finset.mem_sdiff.1 hx).2
              have hmx : x ∈ lastSet σ :=
                Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, by simp [i]⟩
              exact hLσ ▸ hmx
            refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, by simp [i]⟩)
          (fun i _ => by
            refine Finset.prod_bij (fun j _ => (σ ⟨m - t + j.val, by omega⟩).1)
              (fun j _ => by
                have hmj : (σ ⟨m - t + j.val, by omega⟩).1 ∈ lastSet σ :=
                  Finset.mem_image.2 ⟨⟨m - t + j.val, by omega⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩
                exact hLσ ▸ hmj)
              (fun a _ b _ h => Fin.ext (by have := Fin.mk.inj (σ.injective (Subtype.ext h)); omega))
              (fun y hy => by
                have hy' : y ∈ lastSet σ := hLσ.symm ▸ hy
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
                have hk' := (Finset.mem_filter.1 hk).2
                refine ⟨⟨k.val - (m - t), by omega⟩, Finset.mem_univ _, ?_⟩
                congr 2; ext; simp; omega)
              (fun _ _ => rfl))
      rw [hcross]
      have hmul_comm : ∀ a b c : ℚ, a * c * b = a * b * c := fun a b c => by ring
      exact hmul_comm _ _ _
  rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum] at hperm
  have hfac_ne : ((m - t).factorial : ℚ) * (t.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hchoose := Nat.choose_mul_factorial_mul_factorial ht
  have hchooseQ : (m.choose t : ℚ) * (t.factorial : ℚ) * ((m - t).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast hchoose
  apply mul_left_cancel₀ hfac_ne
  rw [hperm, ← hchooseQ]
  ring

private theorem sliceWeight_mul_sliceWeight {I K S : Finset (ℕ × ℕ)} (hIK : I ⊆ K) (hKS : K ⊆ S) :
    sliceWeight I K * sliceWeight K S = sliceWeight I S * sliceWeight (K \ I) (S \ I) := by
  simp only [sliceWeight]
  have hSI : S \ I = (S \ K) ∪ (K \ I) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hSI_disj : Disjoint (S \ K) (K \ I) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  have hK : K = I ∪ (K \ I) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hK_disj : Disjoint I (K \ I) := Finset.disjoint_sdiff
  have hSdiff : (S \ I) \ (K \ I) = S \ K := by
    ext x; simp only [Finset.mem_sdiff]; tauto
  have hsplitK : ∏ u ∈ S \ K, ∏ v ∈ K, (1 + (cellCont v - cellCont u)⁻¹) =
      (∏ u ∈ S \ K, ∏ v ∈ I, (1 + (cellCont v - cellCont u)⁻¹)) *
      (∏ u ∈ S \ K, ∏ v ∈ K \ I, (1 + (cellCont v - cellCont u)⁻¹)) := by
    conv_lhs => arg 2; ext u; rw [hK, Finset.prod_union hK_disj]
    rw [Finset.prod_mul_distrib]
  rw [hSdiff, hSI, Finset.prod_union hSI_disj, hsplitK]
  ring

/-- Subset-sum inversion for `sliceWeight`:
`∑_{I ⊆ K ⊆ S} (-1)^{|S| - |K|} w(I, K) w(K, S) = δ_{I, S}`. -/
private theorem sliceWeight_inversion {S I : Finset (ℕ × ℕ)}
    (hS : Set.InjOn cellCont (S : Set (ℕ × ℕ))) (hIS : I ⊆ S) :
    ∑ K ∈ S.powerset.filter (I ⊆ ·),
      (-1 : ℚ) ^ (S.card - K.card) * sliceWeight I K * sliceWeight K S =
    if I = S then 1 else 0 := by
  have hterm : ∀ K ∈ S.powerset.filter (I ⊆ ·),
      (-1 : ℚ) ^ (S.card - K.card) * sliceWeight I K * sliceWeight K S =
      sliceWeight I S * ((-1 : ℚ) ^ ((S \ I).card - (K \ I).card) * sliceWeight (K \ I) (S \ I)) := by
    intro K hK
    have hKS : K ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1
    have hIK : I ⊆ K := (Finset.mem_filter.1 hK).2
    have hcard : S.card - K.card = (S \ I).card - (K \ I).card := by
      rw [Finset.card_sdiff_of_subset hIS, Finset.card_sdiff_of_subset hIK]
      have := Finset.card_le_card hIK
      have := Finset.card_le_card hKS
      omega
    rw [hcard, mul_assoc, sliceWeight_mul_sliceWeight hIK hKS]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex : ∑ K ∈ S.powerset.filter (I ⊆ ·),
      (-1 : ℚ) ^ ((S \ I).card - (K \ I).card) * sliceWeight (K \ I) (S \ I) =
      ∑ L ∈ (S \ I).powerset, (-1 : ℚ) ^ ((S \ I).card - L.card) * sliceWeight L (S \ I) := by
    refine Finset.sum_bij (fun K _ => K \ I)
      (fun K hK => Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1) subset_rfl))
      (fun K₁ hK₁ K₂ hK₂ h => by
        have h1 := (Finset.mem_filter.1 hK₁).2
        have h2 := (Finset.mem_filter.1 hK₂).2
        ext x
        by_cases hx : x ∈ I
        · exact iff_of_true (h1 hx) (h2 hx)
        · have := Finset.ext_iff.1 h x
          simpa [Finset.mem_sdiff, hx] using this)
      (fun L hL => by
        have hLsub : L ⊆ S \ I := Finset.mem_powerset.1 hL
        refine ⟨I ∪ L, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.union_subset hIS (hLsub.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1 h2
          · exact h1
        · intro hx; exact ⟨Or.inr hx, (Finset.mem_sdiff.1 (hLsub hx)).2⟩)
      (fun _ _ => rfl)
  rw [hreindex]
  set U := S \ I with hUdef
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (U.card + 1))
    (fun L hL => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hL))))]
  have hgroup : ∀ t ∈ Finset.range (U.card + 1),
      ∑ L ∈ U.powerset.filter (fun L => L.card = t), (-1 : ℚ) ^ (U.card - L.card) * sliceWeight L U =
      (-1 : ℚ) ^ (U.card - t) * (U.card.choose t : ℚ) := by
    intro t ht
    have htU : t ≤ U.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have hfilt : U.powerset.filter (fun L => L.card = t) = U.powersetCard t := by
      ext L; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_powersetCard.1 hL).2]),
      ← Finset.mul_sum, sum_sliceWeight_card (hS.mono (Finset.coe_subset.2 Finset.sdiff_subset)) htU]
  rw [Finset.sum_congr rfl hgroup]
  have hbin : ∑ t ∈ Finset.range (U.card + 1), (-1 : ℚ) ^ (U.card - t) * (U.card.choose t : ℚ) =
      (1 + (-1 : ℚ)) ^ U.card := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hbin]
  by_cases hIU : I = S
  · subst hIU
    simp [U, sliceWeight]
  · have hUpos : U.card ≠ 0 := by
      intro h0
      have hsub : S ⊆ I := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
      exact hIU (Finset.Subset.antisymm hIS hsub)
    rw [show (1 + (-1 : ℚ)) = 0 by ring, zero_pow hUpos, mul_zero, ite_eq_right hIU]

/-- Row-multilinearity expansion of `det (A - B)` over subsets of rows. -/
private theorem det_update_sub_aux {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) :
    ∀ (T : Finset (Fin k)) (C : Matrix (Fin k) (Fin k) ℚ),
      (Matrix.of fun i j => if i ∈ T then A i j - B i j else C i j).det =
        ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card *
          (Matrix.of fun i j => if i ∈ S then B i j else if i ∈ T then A i j else C i j).det := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro C; simp
  | @insert r T hr ih =>
    intro C
    let M0 : Matrix (Fin k) (Fin k) ℚ :=
      Matrix.of fun i j => if i ∈ T then A i j - B i j else C i j
    have hEq : (Matrix.of fun i j => if i ∈ insert r T then A i j - B i j else C i j) =
        M0.updateRow r (A r + (-1 : ℚ) • B r) := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [M0, sub_eq_add_neg]
      · simp [M0, hir]
    rw [hEq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hA : M0.updateRow r (A r) =
        Matrix.of fun i j => if i ∈ T then A i j - B i j else (C.updateRow r (A r)) i j := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [hr]
      · simp [M0, hir]
    have hB : M0.updateRow r (B r) =
        Matrix.of fun i j => if i ∈ T then A i j - B i j else (C.updateRow r (B r)) i j := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [hr]
      · simp [M0, hir]
    rw [hA, hB, ih, ih, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        refine congrArg ((-1 : ℚ) ^ S.card * ·) (congrArg Matrix.det ?_)
        ext i j
        have hrS : r ∉ S := fun h => hr (Finset.mem_powerset.1 hS h)
        by_cases hir : i = r
        · subst hir; simp [hrS, hr]
        · simp [hir]
      · rw [Finset.mul_sum, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => by
          have hr1 : r ∉ S₁ := fun h' => hr (Finset.mem_powerset.1 hS₁ h')
          have hr2 : r ∉ S₂ := fun h' => hr (Finset.mem_powerset.1 hS₂ h')
          have := congrArg (fun U => U.erase r) h
          simpa [Finset.erase_insert hr1, Finset.erase_insert hr2] using this)]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hrS : r ∉ S := fun h => hr (Finset.mem_powerset.1 hS h)
        rw [Finset.card_insert_of_notMem hrS, pow_succ, mul_comm ((-1 : ℚ) ^ S.card) (-1), mul_assoc]
        refine congrArg ((-1 : ℚ) * ·) (congrArg ((-1 : ℚ) ^ S.card * ·) (congrArg Matrix.det ?_))
        ext i j
        by_cases hir : i = r
        · subst hir; simp [hr]
        · simp [hir]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨S', _, rfl⟩ := Finset.mem_image.1 hS2
      exact hr (Finset.mem_powerset.1 hS1 (Finset.mem_insert_self r S'))

private theorem det_sub_rows {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) :
    (A - B).det = ∑ S : Finset (Fin k),
      (-1 : ℚ) ^ S.card * (Matrix.of fun i j => if i ∈ S then B i j else A i j).det := by
  have h := det_update_sub_aux A B Finset.univ A
  have h1 : (Matrix.of fun i j => if i ∈ (Finset.univ : Finset (Fin k)) then A i j - B i j else A i j) = A - B := by
    ext i j; simp
  rw [h1] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine congrArg ((-1 : ℚ) ^ S.card * ·) (congrArg Matrix.det ?_)
  ext i j; simp

/-- Shifted Vandermonde ratio `Δ(z + 1_S) / Δ(z) = ∏_{u ∉ S, w ∈ S} (1 + 1 / (z_w - z_u))`. -/
private theorem vandermonde_shift_div {k : ℕ} (z : Fin k → ℚ)
    (hz : ∀ i j : Fin k, i ≠ j → z i ≠ z j) (S : Finset (Fin k)) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        ((if j ∈ S then z j + 1 else z j) - (if i ∈ S then z i + 1 else z i))) /
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)) =
    ∏ u ∈ Finset.univ \ S, ∏ w ∈ S, (1 + (z w - z u)⁻¹) := by
  let v : Fin k → ℚ := fun i => if i ∈ S then z i + 1 else z i
  change (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v j - v i)) /
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)) = _
  rw [← Finset.prod_div_distrib]
  simp_rw [← Finset.prod_div_distrib]
  have hstep1 : ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((v j - v i) / (z j - z i)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
        ((v p.2 - v p.1) / (z p.2 - z p.1)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.1, p.2))
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.1 (Finset.mem_sigma.1 hp).2⟩)
      (fun a _ b _ h => Sigma.ext (Prod.ext_iff.1 h).1 (heq_of_eq (Prod.ext_iff.1 h).2))
      (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.2 (Finset.mem_filter.1 hp).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hstep1, ← Finset.prod_product']
  let cross : Finset (Fin k × Fin k) :=
    (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).filter
      fun p => (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)
  have hdrop : ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      ((v p.2 - v p.1) / (z p.2 - z p.1)) =
      ∏ p ∈ cross, ((v p.2 - v p.1) / (z p.2 - z p.1)) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnc => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    have hne : z p.2 - z p.1 ≠ 0 := sub_ne_zero.2 (hz p.2 p.1 hlt.ne')
    have hsame : (p.1 ∈ S ↔ p.2 ∈ S) := by
      simp only [cross, Finset.mem_filter, hp, true_and] at hnc
      tauto
    by_cases h1 : p.1 ∈ S
    · have h2 : p.2 ∈ S := hsame.1 h1
      simp only [v, h1, h2, ite_true, add_sub_add_right_eq_sub, div_self hne]
    · have h2 : p.2 ∉ S := fun h => h1 (hsame.2 h)
      simp only [v, h1, h2, ite_false, div_self hne]
  rw [hdrop]
  refine Finset.prod_bij (fun p _ => if p.1 ∈ S then (p.2, p.1) else (p.1, p.2))
    (fun p hp => by
      have hc := (Finset.mem_filter.1 hp).2
      split_ifs with h1
      · rcases hc with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩, h1⟩
        · exact absurd h1 h1'
      · rcases hc with ⟨h1', _⟩ | ⟨_, h2⟩
        · exact absurd h1' h1
        · exact Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩, h2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).2
      have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).2
      split_ifs at heq with h1 h2 <;> simp only [Prod.mk.injEq] at heq <;> obtain ⟨e1, e2⟩ := heq
      · exact Prod.ext e2 e1
      · rw [e1, e2] at hlt1; exact (lt_asymm hlt1 hlt2).elim
      · rw [e1, e2] at hlt1; exact (lt_asymm hlt1 hlt2).elim
      · exact Prod.ext e1 e2)
    (fun q hq => by
      obtain ⟨hu, hw⟩ := Finset.mem_product.1 hq
      have hu' : q.1 ∉ S := (Finset.mem_sdiff.1 hu).2
      have hne : q.1 ≠ q.2 := fun h => hu' (h ▸ hw)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
          Or.inr ⟨hu', hw⟩⟩, by simp [hu']⟩
      · refine ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
          Or.inl ⟨hw, hu'⟩⟩, by simp [hw]⟩)
    (fun p hp => by
      have hlt : p.1 < p.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have hne1 : z p.2 - z p.1 ≠ 0 := sub_ne_zero.2 (hz p.2 p.1 hlt.ne')
      have hne2 : z p.1 - z p.2 ≠ 0 := sub_ne_zero.2 (hz p.1 p.2 hlt.ne)
      have hc := (Finset.mem_filter.1 hp).2
      split_ifs with h1
      · rcases hc with ⟨_, h2⟩ | ⟨h1', _⟩
        · simp only [v, h1, h2, ite_true, ite_false]
          field_simp [hne1, hne2]; ring
        · exact absurd h1 h1'
      · rcases hc with ⟨h1', _⟩ | ⟨_, h2⟩
        · exact absurd h1' h1
        · simp only [v, h1, h2, ite_true, ite_false]
          field_simp [hne1]; ring)

/-- Determinant expansion of `markedSwapMatrix` into the alternating subset sum over `J`. -/
private theorem det_markedSwapMatrix_eq_sum (X : Finset (ℕ × ℕ)) (cs : List (ℕ × ℕ))
    (hcs : cs.Pairwise fun x y => cellCont x < cellCont y) :
    ((-1 : ℚ) ^ cs.length / vandermondeProd (cs.map cellCont)) * (markedSwapMatrix X cs).det =
      ∑ K ∈ cs.toFinset.powerset,
        (-1 : ℚ) ^ (cs.toFinset.card - K.card) * sliceWeight K cs.toFinset *
          ∏ c ∈ K, horizStripFactor X c := by
  set k := cs.length with hk
  have hnd : cs.Nodup := hcs.imp fun h heq => by subst heq; exact lt_irrefl _ h
  have hcard : cs.toFinset.card = k := List.toFinset_card_of_nodup hnd
  let z : Fin k → ℚ := fun i => cellCont cs[i]
  have hz_inj : ∀ i j : Fin k, i ≠ j → z i ≠ z j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (List.pairwise_iff_getElem.1 hcs i.val j.val i.2 j.2 hlt).ne
    · exact (List.pairwise_iff_getElem.1 hcs j.val i.val j.2 i.2 hlt).ne'
  have hvand_eq : vandermondeProd (cs.map cellCont) = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
    unfold vandermondeProd
    have hmap_len : (cs.map cellCont).length = k := List.length_map _
    refine Fintype.prod_equiv (finCongr hmap_len) _ _ fun i => ?_
    refine Finset.prod_bij (fun j _ => finCongr hmap_len j)
      (fun j hj => Finset.mem_Ioi.2 (Fin.lt_def.2 (by
        have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simpa using this)))
      (fun _ _ _ _ h => (finCongr hmap_len).injective h)
      (fun j hj => ⟨(finCongr hmap_len).symm j,
        Finset.mem_Ioi.2 (Fin.lt_def.2 (by
          have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simpa using this)), by simp⟩)
      (fun j _ => by simp [z])
  let A : Matrix (Fin k) (Fin k) ℚ := fun i j => z i ^ j.val
  let B : Matrix (Fin k) (Fin k) ℚ := fun i j => horizStripFactor X cs[i] * (z i + 1) ^ j.val
  have hM : markedSwapMatrix X cs = A - B := by ext i j; rfl
  rw [hM, det_sub_rows A B, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ => S.image fun i : Fin k => cs[i])
    (fun S _ => Finset.mem_powerset.2 fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact List.mem_toFinset.2 (List.getElem_mem _))
    (fun S₁ _ S₂ _ heq => by
      ext i
      constructor <;> intro hi
      · have hmem : cs[i] ∈ S₂.image (fun j : Fin k => cs[j]) := heq ▸ Finset.mem_image_of_mem _ hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
        have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hji)
        rwa [← this]
      · have hmem : cs[i] ∈ S₁.image (fun j : Fin k => cs[j]) := heq.symm ▸ Finset.mem_image_of_mem _ hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
        have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hji)
        rwa [← this])
    (fun K hK => by
      have hKsub := Finset.mem_powerset.1 hK
      refine ⟨Finset.univ.filter fun i : Fin k => cs[i] ∈ K, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 (hKsub hx))
        exact ⟨⟨idx, hidx⟩, hx, rfl⟩)
    (fun S _ => ?_)
  have hinj_get : Function.Injective (fun i : Fin k => cs[i]) := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  let v : Fin k → ℚ := fun i => if i ∈ S then z i + 1 else z i
  let d : Fin k → ℚ := fun i => if i ∈ S then horizStripFactor X cs[i] else 1
  have hfac : (Matrix.of fun i j => if i ∈ S then B i j else A i j) =
      Matrix.diagonal d * Matrix.vandermonde v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, d, v, A, B]
    split_ifs <;> ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  have hd_prod : ∏ i : Fin k, d i = ∏ c ∈ S.image (fun i : Fin k => cs[i]), horizStripFactor X c := by
    rw [Finset.prod_image (fun a _ b _ h => hinj_get h)]
    simp only [d, Finset.prod_ite_mem, Finset.univ_inter]
  have hsw : sliceWeight (S.image fun i : Fin k => cs[i]) cs.toFinset =
      ∏ u ∈ Finset.univ \ S, ∏ w ∈ S, (1 + (z w - z u)⁻¹) := by
    rw [sliceWeight]
    have hsdiff : cs.toFinset \ (S.image fun i : Fin k => cs[i]) =
        (Finset.univ \ S).image (fun i : Fin k => cs[i]) := by
      ext x
      simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hnot⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hx
        exact ⟨⟨idx, hidx⟩, fun h => hnot ⟨⟨idx, hidx⟩, h, rfl⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨List.getElem_mem _, fun ⟨j, hj, hji⟩ => hi (hinj_get hji ▸ hj)⟩
    rw [hsdiff, Finset.prod_image (fun a _ b _ h => hinj_get h)]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Finset.prod_image (fun a _ b _ h => hinj_get h)]
  have hvand_ratio : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v j - v i)) /
      vandermondeProd (cs.map cellCont) =
      sliceWeight (S.image fun i : Fin k => cs[i]) cs.toFinset := by
    rw [hvand_eq, hsw]
    exact vandermonde_shift_div z hz_inj S
  rw [hd_prod, hcard, Finset.card_image_of_injective _ hinj_get]
  have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ S.card = (-1 : ℚ) ^ (k - S.card) := by
    have hSk : S.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    calc (-1 : ℚ) ^ k * (-1 : ℚ) ^ S.card
        = (-1 : ℚ) ^ (k + S.card) := (pow_add _ _ _).symm
      _ = (-1 : ℚ) ^ (k - S.card + 2 * S.card) := by congr 1; omega
      _ = (-1 : ℚ) ^ (k - S.card) * (-1 : ℚ) ^ (2 * S.card) := pow_add _ _ _
      _ = (-1 : ℚ) ^ (k - S.card) := by rw [pow_mul]; norm_num
  calc
    ((-1 : ℚ) ^ k / vandermondeProd (cs.map cellCont)) *
        ((-1 : ℚ) ^ S.card * ((∏ c ∈ S.image (fun i : Fin k => cs[i]), horizStripFactor X c) *
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v j - v i)))
      = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ S.card) *
          ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v j - v i)) / vandermondeProd (cs.map cellCont)) *
          ∏ c ∈ S.image (fun i : Fin k => cs[i]), horizStripFactor X c := by ring
    _ = _ := by rw [hpow, hvand_ratio]

end SliceAlgebra

/-! ### Section 4: Exact rank-1 formula for `SQ`, double-coset expansion, and marked-swap trace -/

section SeminormalTrace

open Seminormal hiding ext

private theorem noHoriz_injOn_cont {n : ℕ} {μ : YoungDiagram} {p L : ℕ} (e : Fil n μ)
    (he : IsStd e) (hnh : NoHoriz (cellsIn e p L)) :
    Set.InjOn cellCont (cellsIn e p L : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_cellsIn.1 hy
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨l, h1, h2, h3⟩ := he.exists_right_between hlt hxy
    have hl : p ≤ l.val ∧ l.val < p + L := ⟨by rw [Fin.lt_def] at h1; omega, by rw [Fin.lt_def] at h2; omega⟩
    exact hnh _ hx (h3 ▸ mem_cellsIn.2 ⟨l, hl, rfl⟩)
  · obtain ⟨l, h1, h2, h3⟩ := he.exists_right_between hlt hxy.symm
    have hl : p ≤ l.val ∧ l.val < p + L := ⟨by rw [Fin.lt_def] at h1; omega, by rw [Fin.lt_def] at h2; omega⟩
    exact hnh _ hy (h3 ▸ mem_cellsIn.2 ⟨l, hl, rfl⟩)

/-- The vertical-strip left eigenvector weight `L_vert(e)` on block `[p, p+L)`. -/
private def Lvert {n : ℕ} {μ : YoungDiagram} (p L : ℕ) (h : p + L ≤ n) (e : Fil n μ) : ℚ :=
  ∏ i : Fin L, ∏ j ∈ Finset.Ioi i,
    (1 - (cellCont (cellOf e ⟨p + j.val, by omega⟩) - cellCont (cellOf e ⟨p + i.val, by omega⟩))⁻¹)

private theorem Lvert_sw_ratio {n : ℕ} {μ : YoungDiagram} {p L : ℕ} (h : p + L ≤ n)
    (e : Fil n μ) {k : ℕ} (hk : k + 1 < n) (hp : p ≤ k) (hL : k + 1 < p + L) :
    Lvert p L h (sw k hk e) * (1 - (Seminormal.D k hk e)⁻¹) =
      Lvert p L h e * (1 + (Seminormal.D k hk e)⁻¹) := by
  let r : Fin L := ⟨k - p, by omega⟩
  let r' : Fin L := ⟨k - p + 1, by omega⟩
  have hr : p + r.val = k := by simp [r]; omega
  have hr' : p + r'.val = k + 1 := by simp [r']; omega
  have hrr' : r < r' := by simp [Fin.lt_def, r, r']
  let P : Finset (Fin L × Fin L) := Finset.univ.filter fun q => q.1 < q.2
  have hLvert_P : ∀ f : Fil n μ, Lvert p L h f =
      ∏ q ∈ P, (1 - (cellCont (cellOf f ⟨p + q.2.val, by omega⟩) -
        cellCont (cellOf f ⟨p + q.1.val, by omega⟩))⁻¹) := by
    intro f
    unfold Lvert
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2))
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.1 (Finset.mem_sigma.1 hx).2⟩)
      (fun a _ b _ heq => Sigma.ext (Prod.ext_iff.1 heq).1 (heq_of_eq (Prod.ext_iff.1 heq).2))
      (fun q hq => ⟨⟨q.1, q.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.2 (Finset.mem_filter.1 hq).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hLvert_P (sw k hk e), hLvert_P e]
  have hmem : (r, r') ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hrr'⟩
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hcell_sw : ∀ i : Fin L,
      cellOf (sw k hk e) ⟨p + i.val, by omega⟩ =
        cellOf e ⟨p + (Equiv.swap r r' i).val, by omega⟩ := by
    intro i
    rw [cellOf_sw]
    congr 1
    by_cases h1 : i = r
    · subst h1
      apply Fin.ext
      have e1 : (⟨p + r.val, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext hr
      rw [e1, Equiv.swap_apply_left]
      dsimp only
      rw [Equiv.swap_apply_left]
      exact hr'.symm
    · by_cases h2 : i = r'
      · subst h2
        apply Fin.ext
        have e2 : (⟨p + r'.val, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext hr'
        rw [e2, Equiv.swap_apply_right]
        dsimp only
        rw [Equiv.swap_apply_right]
        exact hr.symm
      · apply Fin.ext
        rw [Equiv.swap_apply_of_ne_of_ne]
        · dsimp only
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro heq; apply h1; apply Fin.ext; have := congrArg Fin.val heq; simp [r] at this ⊢; omega
        · intro heq; apply h2; apply Fin.ext; have := congrArg Fin.val heq; simp [r'] at this ⊢; omega
  have hrest : ∏ q ∈ P.erase (r, r'),
      (1 - (cellCont (cellOf (sw k hk e) ⟨p + q.2.val, by omega⟩) -
        cellCont (cellOf (sw k hk e) ⟨p + q.1.val, by omega⟩))⁻¹) =
      ∏ q ∈ P.erase (r, r'),
      (1 - (cellCont (cellOf e ⟨p + q.2.val, by omega⟩) -
        cellCont (cellOf e ⟨p + q.1.val, by omega⟩))⁻¹) := by
    let swP : Fin L × Fin L → Fin L × Fin L := fun q => (Equiv.swap r r' q.1, Equiv.swap r r' q.2)
    have hswP_mem : ∀ q ∈ P.erase (r, r'), swP q ∈ P.erase (r, r') := by
      intro q hq
      have hne : q ≠ (r, r') := Finset.ne_of_mem_erase hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hq)).2
      have hlt' : Equiv.swap r r' q.1 < Equiv.swap r r' q.2 := by
        simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff, r, r'] at hlt ⊢
        split_ifs at * <;> try omega
        · exfalso; apply hne; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      refine Finset.mem_erase.2 ⟨fun heq => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩⟩
      have e1 : Equiv.swap r r' q.1 = r := congrArg Prod.fst heq
      have e2 : Equiv.swap r r' q.2 = r' := congrArg Prod.snd heq
      have hq1 : q.1 = r' := by simpa using congrArg (Equiv.swap r r') e1
      have hq2 : q.2 = r := by simpa using congrArg (Equiv.swap r r') e2
      rw [hq1, hq2] at hlt
      exact lt_asymm hlt hrr'
    refine Finset.prod_bij (fun q _ => swP q) hswP_mem
      (fun a _ b _ heq => Prod.ext ((Equiv.swap r r').injective (congrArg Prod.fst heq))
        ((Equiv.swap r r').injective (congrArg Prod.snd heq)))
      (fun q hq => ⟨swP q, hswP_mem q hq, by simp [swP]⟩)
      (fun q _ => by rw [hcell_sw q.1, hcell_sw q.2])
  rw [hrest]
  have hhead_e : cellCont (cellOf e ⟨p + r'.val, by omega⟩) -
      cellCont (cellOf e ⟨p + r.val, by omega⟩) = Seminormal.D k hk e := by
    simp only [Seminormal.D, cellCont_eq_cont]
    have e1 : (⟨p + r'.val, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext hr'
    have e2 : (⟨p + r.val, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext hr
    rw [e1, e2]
  have hhead_sw : cellCont (cellOf (sw k hk e) ⟨p + r'.val, by omega⟩) -
      cellCont (cellOf (sw k hk e) ⟨p + r.val, by omega⟩) = -Seminormal.D k hk e := by
    rw [hcell_sw r', hcell_sw r]
    have e1 : (⟨p + (Equiv.swap r r' r').val, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
      apply Fin.ext; dsimp only; rw [Equiv.swap_apply_right]; exact hr
    have e2 : (⟨p + (Equiv.swap r r' r).val, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := by
      apply Fin.ext; dsimp only; rw [Equiv.swap_apply_left]; exact hr'
    rw [e1, e2]
    simp only [Seminormal.D, cellCont_eq_cont]; ring
  rw [hhead_e, hhead_sw, inv_neg, sub_neg_eq_add]
  ring

open Classical in
/-- Left multiplication of `Lvert` on a vertical-strip fibre by `M k hk` multiplies by `-1`. -/
private theorem sum_Lvert_mul_M {n : ℕ} {μ : YoungDiagram} {p L : ℕ} (h : p + L ≤ n)
    (c₀ : SYT n μ) (hnh : NoHoriz (cellsIn c₀.1 p L)) {k : ℕ} (hk : k + 1 < n)
    (hp : p ≤ k) (hL : k + 1 < p + L) (c' : SYT n μ) :
    ∑ c : SYT n μ,
      (if AgreeOut p L c.1 c₀.1 then Lvert p L h c.1 else 0) * M (μ := μ) k hk c c' =
      -(if AgreeOut p L c'.1 c₀.1 then Lvert p L h c'.1 else 0) := by
  simp only [M, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  have hsum1 : ∑ c : SYT n μ, (if c' = c then
      (if AgreeOut p L c.1 c₀.1 then Lvert p L h c.1 else 0) * (Seminormal.D k hk c.1)⁻¹ else 0) =
      (if AgreeOut p L c'.1 c₀.1 then Lvert p L h c'.1 else 0) * (Seminormal.D k hk c'.1)⁻¹ := by
    rw [Finset.sum_eq_single c']
    · simp
    · intro c _ hc; exact ite_eq_right_iff.2 fun h' => absurd h'.symm hc
    · simp
  have hsum2 : ∑ c : SYT n μ, (if c'.1 = sw k hk c.1 then
      (if AgreeOut p L c.1 c₀.1 then Lvert p L h c.1 else 0) * (1 + (Seminormal.D k hk c.1)⁻¹) else 0) =
      if hs : IsStd (sw k hk c'.1) then
        (if AgreeOut p L (sw k hk c'.1) c₀.1 then Lvert p L h (sw k hk c'.1) else 0) *
          (1 - (Seminormal.D k hk c'.1)⁻¹)
      else 0 := by
    by_cases hs : IsStd (sw k hk c'.1)
    · simp only [hs, dite_true]
      rw [Finset.sum_eq_single (⟨sw k hk c'.1, hs⟩ : SYT n μ)]
      · simp only [sw_sw, ite_true, D_sw, inv_neg, ← sub_eq_add_neg]
      · intro c _ hc
        exact ite_eq_right_iff.2 fun h' => absurd (Subtype.ext (show c.1 = sw k hk c'.1 by rw [h', sw_sw])) hc
      · simp
    · simp only [hs, dite_false]
      refine Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h' => ?_
      exact absurd (by rw [h', sw_sw]; exact c.2) hs
  rw [hsum1, hsum2]
  have hag_iff : AgreeOut p L (sw k hk c'.1) c₀.1 ↔ AgreeOut p L c'.1 c₀.1 :=
    ⟨fun h1 => (agreeOut_sw c'.1 hk hp hL).symm.trans h1,
     fun h1 => (agreeOut_sw c'.1 hk hp hL).trans h1⟩
  by_cases hag : AgreeOut p L c'.1 c₀.1
  · simp only [hag, hag_iff, ite_true]
    split_ifs with hs
    · rw [Lvert_sw_ratio h c'.1 hk hp hL]; ring
    · have hle := (isStd_sw_iff c'.2 k hk).not.1 hs
      push Not at hle
      rcases c'.2.adj_of_le hk hle with hadj | hadj
      · exfalso
        have hS : cellsIn c'.1 p L = cellsIn c₀.1 p L := hag.cellsIn_eq
        have h1 : cellOf c'.1 ⟨k, by omega⟩ ∈ cellsIn c₀.1 p L :=
          hS ▸ mem_cellsIn.2 ⟨⟨k, by omega⟩, ⟨hp, by simp; omega⟩, rfl⟩
        have h2 : cellOf c'.1 ⟨k + 1, hk⟩ ∈ cellsIn c₀.1 p L :=
          hS ▸ mem_cellsIn.2 ⟨⟨k + 1, hk⟩, ⟨by simp; omega, hL⟩, rfl⟩
        exact hnh _ h1 (hadj ▸ h2)
      · have hD : Seminormal.D k hk c'.1 = -1 := by
          simp only [Seminormal.D, hadj, cont]; push_cast; ring
        rw [hD]; ring
  · simp [hag, hag_iff]

open Classical in
/-- On a vertical-strip fibre, the sum of `Lvert` over standard fillings is `L!`. -/
private theorem sum_Lvert_fibre {n : ℕ} {μ : YoungDiagram} {p L : ℕ} (h : p + L ≤ n)
    (c₀ : SYT n μ) (hnh : NoHoriz (cellsIn c₀.1 p L)) :
    ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => AgreeOut p L c.1 c₀.1), Lvert p L h c.1 =
      (L.factorial : ℚ) := by
  set S := cellsIn c₀.1 p L with hSdef
  have hScard : S.card = L := by
    rw [hSdef, cellsIn, Finset.card_image_of_injective _ (cellOf_injective c₀.1)]
    have hf : (Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val < p + L) =
        (Finset.Ico p (p + L)).attachFin (fun x hx => by have := (Finset.mem_Ico.1 hx).2; omega) := by
      ext i; simp [Finset.mem_Ico]
    rw [hf, Finset.card_attachFin, Nat.card_Ico]; omega
  have hinj : Set.InjOn cellCont (S : Set (ℕ × ℕ)) := noHoriz_injOn_cont c₀.1 c₀.2 hnh
  rw [← sum_Lvert_perm L S hScard cellCont hinj]
  -- Embed the fibre into `Fin L ≃ S` and show every non-standard ordering has weight `0`
  let toPerm : (c : SYT n μ) → AgreeOut p L c.1 c₀.1 → (Fin L ≃ S) := fun c hc =>
    Equiv.ofBijective
      (fun i : Fin L => ⟨cellOf c.1 ⟨p + i.val, by omega⟩, by
        rw [hSdef, ← hc.cellsIn_eq]
        exact mem_cellsIn.2 ⟨⟨p + i.val, by omega⟩, ⟨by simp, by simp⟩, rfl⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => by
        have := cellOf_injective c.1 (Subtype.mk.inj hij)
        have hval := Fin.mk.inj this
        exact Fin.ext (by omega),
        by rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩)
  let fib : Finset (SYT n μ) := Finset.univ.filter (fun c : SYT n μ => AgreeOut p L c.1 c₀.1)
  have hfib_mem : ∀ c : fib, AgreeOut p L c.1.1 c₀.1 := fun c =>
    ((Finset.mem_filter (p := fun d : SYT n μ => AgreeOut p L d.1 c₀.1)).1 c.2).2
  let imgF : Finset (Fin L ≃ S) := fib.attach.image fun c => toPerm c.1 (hfib_mem c)
  have hsum_img : ∑ c ∈ fib, Lvert p L h c.1 =
      ∑ σ ∈ imgF, ∏ i : Fin L, ∏ j ∈ Finset.Ioi i, (1 - (cellCont (σ j) - cellCont (σ i))⁻¹) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_bij (fun c _ => toPerm c.1 (hfib_mem c))
      (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_attach _ c))
      (fun c₁ _ c₂ _ heq => by
        have h1 := hfib_mem c₁
        have h2 := hfib_mem c₂
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro i
        by_cases hi : p ≤ i.val ∧ i.val < p + L
        · apply Subtype.ext
          change cellOf c₁.1.1 i = cellOf c₂.1.1 i
          have hhi : i = ⟨p + (i.val - p), by omega⟩ := Fin.ext (by simp; omega)
          rw [hhi]
          exact congrArg (fun (e : Fin L ≃ S) => (e ⟨i.val - p, by omega⟩).1) heq
        · rw [h1 i (by omega), h2 i (by omega)])
      (fun σ hσ => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hσ
        exact ⟨c, Finset.mem_attach _ c, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_img]
  refine Finset.sum_subset (Finset.subset_univ imgF) fun σ _ hσ_not => ?_
  -- Construct the filling `e_σ` agreeing with `c₀` outside `[p, p+L)` and equal to `σ` on `[p, p+L)`
  have hmem_μ : ∀ x ∈ S, x ∈ μ.cells := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_cellsIn.1 hx
    exact (YoungDiagram.mem_cells _).2 (cellOf_mem c₀.1 i)
  let g : Fin n → μ.cells := fun i =>
    if hi : p ≤ i.val ∧ i.val < p + L then ⟨(σ ⟨i.val - p, by omega⟩).1, hmem_μ _ (σ _).2⟩
    else c₀.1 i
  have hgbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by rw [Fintype.card_fin, ← Fintype.card_congr c₀.1, Fintype.card_fin]⟩
    intro i j hij
    by_cases hi : p ≤ i.val ∧ i.val < p + L <;> by_cases hj : p ≤ j.val ∧ j.val < p + L
    · dsimp only [g] at hij; rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
      have hsub : (σ ⟨i.val - p, by omega⟩).1 = (σ ⟨j.val - p, by omega⟩).1 := Subtype.mk.inj hij
      have := Fin.mk.inj (σ.injective (Subtype.ext hsub))
      exact Fin.ext (by omega)
    · dsimp only [g] at hij; rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
      have hmemS : cellOf c₀.1 j ∈ S := by
        change (c₀.1 j).1 ∈ S; rw [← hij]; exact (σ _).2
      exact absurd hmemS (notMem_cellsIn c₀.1 p L j (by omega))
    · dsimp only [g] at hij; rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
      have hmemS : cellOf c₀.1 i ∈ S := by
        change (c₀.1 i).1 ∈ S; rw [hij]; exact (σ _).2
      exact absurd hmemS (notMem_cellsIn c₀.1 p L i (by omega))
    · dsimp only [g] at hij; rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
      exact c₀.1.injective hij
  let e : Fil n μ := Equiv.ofBijective g hgbij
  have hag : AgreeOut p L e c₀.1 := by
    intro i hi
    change g i = c₀.1 i
    simp [g, show ¬(p ≤ i.val ∧ i.val < p + L) by omega]
  have hnot_std : ¬ IsStd e := by
    intro hstd
    apply hσ_not
    refine Finset.mem_image.2 ⟨⟨⟨e, hstd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hag⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    apply Equiv.ext; intro i; apply Subtype.ext
    change (g ⟨p + i.val, by omega⟩).1 = (σ i).1
    have hi : p ≤ p + i.val ∧ p + i.val < p + L := by omega
    dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hi)]
    exact congrArg (fun j => (σ j).1) (Fin.ext (by simp))
  -- Extract `i < j` in `Fin L` with `σ j ≤ σ i`
  simp only [IsStd, not_forall, not_le] at hnot_std
  obtain ⟨a, b, hab_le, hba_lt⟩ := hnot_std
  have hcell_in : ∀ (i : Fin n) (hi : p ≤ i.val ∧ i.val < p + L),
      cellOf e i = (σ ⟨i.val - p, by omega⟩).1 := fun i hi => by
    change (g i).1 = _; dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hi)]
  have hcell_out : ∀ i : Fin n, ¬(p ≤ i.val ∧ i.val < p + L) →
      cellOf e i = cellOf c₀.1 i := fun i hi => by
    change (g i).1 = _; dsimp only [g]; rw [dite_eq_right_of_eq_false (eq_false hi)]; rfl
  have ha_in : p ≤ a.val ∧ a.val < p + L := by
    by_contra hna
    rw [hcell_out a hna] at hab_le
    by_cases hnb : p ≤ b.val ∧ b.val < p + L
    · rw [hcell_in b hnb] at hab_le
      obtain ⟨j0, hj0, hj0e⟩ := mem_cellsIn.1 (σ ⟨b.val - p, by omega⟩).2
      rw [← hj0e] at hab_le
      have := c₀.2 a j0 hab_le
      rw [Fin.le_def] at this; rw [Fin.lt_def] at hba_lt; omega
    · rw [hcell_out b hnb] at hab_le
      exact not_le.2 hba_lt (c₀.2 a b hab_le)
  have hb_in : p ≤ b.val ∧ b.val < p + L := by
    by_contra hnb
    rw [hcell_in a ha_in, hcell_out b hnb] at hab_le
    obtain ⟨i0, hi0, hi0e⟩ := mem_cellsIn.1 (σ ⟨a.val - p, by omega⟩).2
    rw [← hi0e] at hab_le
    have := c₀.2 i0 b hab_le
    rw [Fin.le_def] at this; rw [Fin.lt_def] at hba_lt; omega
  rw [hcell_in a ha_in, hcell_in b hb_in] at hab_le
  set u := (σ ⟨a.val - p, by omega⟩).1 with hu
  set v := (σ ⟨b.val - p, by omega⟩).1 with hv
  have huv_ne : u ≠ v := fun h' => by
    have := Fin.mk.inj (σ.injective (Subtype.ext h'))
    rw [Fin.lt_def] at hba_lt; omega
  obtain ⟨ia, hia, hia_eq⟩ := mem_cellsIn.1 (σ ⟨a.val - p, by omega⟩).2
  obtain ⟨ib, hib, hib_eq⟩ := mem_cellsIn.1 (σ ⟨b.val - p, by omega⟩).2
  -- Show `u` and `v` lie in the same column (`u.2 = v.2`) and `u.1 < v.1`
  have hcol_eq : u.2 = v.2 := by
    by_contra hne
    have hlt2 : u.2 < v.2 := lt_of_le_of_ne hab_le.2 hne
    obtain ⟨l, hl, hl1, hl2⟩ := c₀.2.between (i := ia) (j := ib) (x := (u.1, u.2 + 1))
      (by rw [hia_eq]; exact ⟨le_rfl, Nat.le_succ _⟩)
      (by rw [hib_eq]; exact ⟨hab_le.1, hlt2⟩)
    have hl_in : p ≤ l.val ∧ l.val < p + L := by
      rw [Fin.le_def] at hl1 hl2; omega
    exact hnh u (σ _).2 (hl ▸ mem_cellsIn.2 ⟨l, hl_in, rfl⟩)
  have hrow_lt : u.1 < v.1 := lt_of_le_of_ne hab_le.1 fun h1 => huv_ne (Prod.ext h1 hcol_eq)
  -- Every intermediate cell `(u.1 + t, u.2)` lies in `S`; find an adjacent inverted pair
  have hchain : ∀ t ≤ v.1 - u.1, (u.1 + t, u.2) ∈ S := by
    intro t ht
    obtain ⟨l, hl, hl1, hl2⟩ := c₀.2.between (i := ia) (j := ib) (x := (u.1 + t, u.2))
      (by rw [hia_eq]; exact ⟨Nat.le_add_right _ _, le_rfl⟩)
      (by rw [hib_eq, ← hv]; exact ⟨by omega, hcol_eq.le⟩)
    have hl_in : p ≤ l.val ∧ l.val < p + L := by rw [Fin.le_def] at hl1 hl2; omega
    exact hl ▸ mem_cellsIn.2 ⟨l, hl_in, rfl⟩
  let pos : (t : ℕ) → t ≤ v.1 - u.1 → Fin L := fun t ht => σ.symm ⟨(u.1 + t, u.2), hchain t ht⟩
  have hpos_0 : pos 0 (Nat.zero_le _) = ⟨a.val - p, by omega⟩ := by
    apply σ.injective; apply Subtype.ext; simp [pos, hu]
  have hpos_end : pos (v.1 - u.1) le_rfl = ⟨b.val - p, by omega⟩ := by
    apply σ.injective; apply Subtype.ext
    simp only [pos, Equiv.apply_symm_apply]
    rw [← hv]; exact Prod.ext (by omega) hcol_eq
  have hlt_end : pos (v.1 - u.1) le_rfl < pos 0 (Nat.zero_le _) := by
    rw [hpos_0, hpos_end, Fin.lt_def]; rw [Fin.lt_def] at hba_lt; simp; omega
  have hex_step : ∀ d (hd : d ≤ v.1 - u.1), pos d hd < pos 0 (Nat.zero_le _) →
      ∃ t, ∃ ht : t + 1 ≤ v.1 - u.1, pos (t + 1) ht < pos t (by omega) := by
    intro d
    induction d with
    | zero => intro _ hlt; exact absurd hlt (lt_irrefl _)
    | succ d ih =>
      intro hd hlt
      by_cases hstep : pos (d + 1) hd < pos d (by omega)
      · exact ⟨d, hd, hstep⟩
      · exact ih (by omega) (lt_of_le_of_lt (not_lt.1 hstep) hlt)
  obtain ⟨t, ht, hstep⟩ := hex_step (v.1 - u.1) le_rfl hlt_end
  set i0 := pos (t + 1) ht
  set j0 := pos t (by omega)
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  refine Finset.prod_eq_zero (Finset.mem_Ioi.2 hstep) ?_
  have hi0 : (σ i0).1 = (u.1 + (t + 1), u.2) := congrArg Subtype.val (Equiv.apply_symm_apply σ _)
  have hj0 : (σ j0).1 = (u.1 + t, u.2) := congrArg Subtype.val (Equiv.apply_symm_apply σ _)
  rw [hi0, hj0]
  simp only [cellCont]
  push_cast
  have hdiff : ((u.2 : ℚ) - ((u.1 : ℚ) + t)) - ((u.2 : ℚ) - ((u.1 : ℚ) + ((t : ℚ) + 1))) = 1 := by ring
  rw [hdiff]; norm_num

/-- `SQ p L h` preserves fibres of `AgreeOut p L`. -/
private theorem SQ_eq_zero_of_not_agreeOut {n : ℕ} {μ : YoungDiagram} (p L : ℕ) (h : p + L ≤ n)
    {c c' : SYT n μ} (hne : ¬ AgreeOut p L c.1 c'.1) :
    SQ (μ := μ) p L h c c' = 0 := by
  have hrep : ∀ σ : Perm (Fin L), ∀ f : SYT n μ → ℚ,
      (∀ d, f d ≠ 0 → AgreeOut p L d.1 c'.1) →
      ∀ d, (rep n μ (segHom p L h σ) *ᵥ f) d ≠ 0 → AgreeOut p L d.1 c'.1 := by
    intro σ
    refine perm_induction (fun σ => ∀ f : SYT n μ → ℚ,
      (∀ d, f d ≠ 0 → AgreeOut p L d.1 c'.1) →
      ∀ d, (rep n μ (segHom p L h σ) *ᵥ f) d ≠ 0 → AgreeOut p L d.1 c'.1)
      (fun f hf d hd => hf d (by simpa using hd))
      (fun σ₁ σ₂ h₁ h₂ f hf d hd => by
        rw [map_mul, map_mul, ← Matrix.mulVec_mulVec] at hd
        exact h₁ _ (h₂ f hf) d hd)
      (fun i hi f hf d hd => by
        rw [segHom_swap, rep_swap, M_mulVec] at hd
        by_contra hna
        apply hd
        simp only [U, d.2, ite_true]
        have e1 : Seminormal.ext f d.1 = 0 := by
          simp only [Seminormal.ext, d.2, dite_true]
          by_contra h0; exact hna (hf d h0)
        have e2 : Seminormal.ext f (sw (p + i) (by omega) d.1) = 0 := by
          simp only [Seminormal.ext]; split_ifs with hs
          · by_contra h0
            exact hna ((agreeOut_sw d.1 (by omega) (by omega) (by omega)).symm.trans (hf ⟨_, hs⟩ h0))
          · rfl
        rw [e1, e2]; ring) σ
  by_contra hnz
  have hv : (SQ (μ := μ) p L h *ᵥ Pi.single c' 1) c ≠ 0 := by simpa [Matrix.mulVec_single] using hnz
  rw [SQ, Matrix.sum_mulVec, Finset.sum_apply] at hv
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hσ
  exact hne (hrep σ (Pi.single c' 1) (fun d hd => by
    have : d = c' := by by_contra h'; exact hd (by simp [h'])
    rw [this]; exact fun _ _ => rfl) c (right_ne_zero_of_mul hσ))

open Classical in
/-- **Exact rank-1 matrix of `SQ` on every fibre**:
`(SQ p L h)_{c, c'} = L_vert(c') / L!` when `c, c'` agree outside `[p, p+L)` and the block cells
form a vertical strip, and `0` otherwise. -/
private theorem SQ_apply {n : ℕ} {μ : YoungDiagram} (p L : ℕ) (h : p + L ≤ n) (c c' : SYT n μ) :
    SQ (μ := μ) p L h c c' =
      if AgreeOut p L c.1 c'.1 ∧ NoHoriz (cellsIn c.1 p L) then
        Lvert p L h c'.1 / (L.factorial : ℚ)
      else 0 := by
  let R : Matrix (SYT n μ) (SYT n μ) ℚ := fun a b =>
    if AgreeOut p L a.1 b.1 ∧ NoHoriz (cellsIn a.1 p L) then
      Lvert p L h b.1 / (L.factorial : ℚ)
    else 0
  have hR_mul_M : ∀ (i : ℕ) (hi : i + 1 < L), R * M (μ := μ) (p + i) (by omega) = -R := by
    intro i hi
    ext a b
    rw [Matrix.mul_apply, Matrix.neg_apply]
    dsimp only [R]
    by_cases hnh : NoHoriz (cellsIn a.1 p L)
    · have hterm : ∀ d : SYT n μ,
          (if AgreeOut p L a.1 d.1 ∧ NoHoriz (cellsIn a.1 p L) then
            Lvert p L h d.1 / (L.factorial : ℚ) else 0) * M (p + i) (by omega) d b =
          ((L.factorial : ℚ)⁻¹) *
            ((if AgreeOut p L d.1 a.1 then Lvert p L h d.1 else 0) * M (p + i) (by omega) d b) := by
        intro d
        have hsymm : AgreeOut p L a.1 d.1 ↔ AgreeOut p L d.1 a.1 := ⟨AgreeOut.symm, AgreeOut.symm⟩
        simp only [hnh, and_true, hsymm]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun d _ => hterm d, ← Finset.mul_sum,
        sum_Lvert_mul_M h a hnh (by omega) (by omega) (by omega) b]
      have hsymm : AgreeOut p L a.1 b.1 ↔ AgreeOut p L b.1 a.1 := ⟨AgreeOut.symm, AgreeOut.symm⟩
      simp only [hnh, and_true, hsymm]
      split_ifs <;> ring
    · simp [hnh]
  have hR_mul_rep : ∀ σ : Perm (Fin L),
      R * rep n μ (segHom p L h σ) = ((Perm.sign σ : ℤ) : ℚ) • R := by
    refine perm_induction (fun σ => R * rep n μ (segHom p L h σ) = ((Perm.sign σ : ℤ) : ℚ) • R)
      (by simp)
      (fun σ₁ σ₂ h₁ h₂ => by
        rw [map_mul, map_mul, ← Matrix.mul_assoc, h₁, Matrix.smul_mul, h₂, smul_smul,
          Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_comm])
      (fun i hi => by
        rw [segHom_swap, rep_swap, hR_mul_M i hi, Perm.sign_swap (by simp)]
        simp)
  have hR_SQ : R * SQ (μ := μ) p L h = R := by
    rw [SQ, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, hR_mul_rep, smul_smul]
    rw [← Finset.sum_smul]
    have h1 : ∑ σ : Perm (Fin L), ((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ) = 1 := by
      have hs := sign_mul_self_rat (L := L)
      simp only [div_mul_eq_mul_div, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      have : (L.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero L)
      field_simp
    rw [h1, one_smul]
  have hR_SQ_eq : R * SQ (μ := μ) p L h = SQ (μ := μ) p L h := by
    ext a b
    let g : SYT n μ → ℚ := SQ (μ := μ) p L h *ᵥ Pi.single b 1
    have hg : ∀ d, g d = SQ (μ := μ) p L h d b := fun d => by simp [g, Matrix.mulVec_single]
    have hss : SignSym p L (Seminormal.ext g) := signSym_of_mat fun k hk h1 h2 => by
      have : M (μ := μ) k hk * SQ (μ := μ) p L h = -SQ (μ := μ) p L h := by
        obtain ⟨i, rfl⟩ : ∃ i, k = p + i := ⟨k - p, by omega⟩
        exact M_mul_SQ p L h i (by omega)
      simp only [g, Matrix.mulVec_mulVec, this, Matrix.neg_mulVec]
    by_cases hag : AgreeOut p L a.1 b.1
    · by_cases hnh : NoHoriz (cellsIn a.1 p L)
      · rw [Matrix.mul_apply]
        have hconst : ∀ d : SYT n μ, AgreeOut p L d.1 a.1 → SQ (μ := μ) p L h d b = SQ (μ := μ) p L h a b := by
          intro d hd
          have := SignSym.const L p hss d.2 a.2 hd
          simpa [Seminormal.ext, d.2, a.2, hg] using this
        have hsum_zero : ∀ d : SYT n μ, ¬ AgreeOut p L d.1 a.1 → R a d * SQ (μ := μ) p L h d b = 0 := by
          intro d hna
          simp [R, show ¬ AgreeOut p L a.1 d.1 from fun h' => hna h'.symm]
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun d : SYT n μ => AgreeOut p L d.1 a.1),
          Finset.sum_eq_zero (fun d hd => hsum_zero d (Finset.mem_filter.1 hd).2), add_zero]
        have hsum' : ∑ d ∈ Finset.univ.filter (fun d : SYT n μ => AgreeOut p L d.1 a.1),
            R a d * SQ (μ := μ) p L h d b =
            (∑ d ∈ Finset.univ.filter (fun d : SYT n μ => AgreeOut p L d.1 a.1),
              Lvert p L h d.1) / (L.factorial : ℚ) * SQ (μ := μ) p L h a b := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hda := (Finset.mem_filter.1 hd).2
          simp only [R, hda.symm, hnh, and_self, ite_true, hconst d hda]
        rw [hsum', sum_Lvert_fibre h a hnh,
          div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero L)), one_mul]
      · have hR0 : (R * SQ (μ := μ) p L h) a b = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun d _ => by simp [R, hnh]
        rw [hR0]
        -- Since `¬ NoHoriz (cellsIn a.1 p L)`, there are two horizontally adjacent cells in `[p, p+L)`
        simp only [NoHoriz, not_forall, Classical.not_not] at hnh
        obtain ⟨x, hx, hx'⟩ := hnh
        obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
        obtain ⟨j, hj, hjx⟩ := mem_cellsIn.1 hx'
        have hz := SignSym.eq_zero_of_adj (supp_ext g) hss h a.2 hi hj hjx
        simpa [Seminormal.ext, a.2, hg] using hz.symm
    · rw [SQ_eq_zero_of_not_agreeOut p L h hag, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases had : AgreeOut p L a.1 d.1
      · have hdb : ¬ AgreeOut p L d.1 b.1 := fun h' => hag (had.trans h')
        rw [SQ_eq_zero_of_not_agreeOut p L h hdb, mul_zero]
      · simp [R, had]
  have hEq : SQ (μ := μ) p L h = R := hR_SQ_eq.symm.trans hR_SQ
  exact congrFun (congrFun hEq c) c'

/-- The sign of `blockSwap a j` is `(-1)^j` when `a + j + j ≤ n`. -/
private theorem sign_blockSwap {n : ℕ} (a j : ℕ) (h : a + j + j ≤ n) :
    ((Perm.sign (Cone.blockSwap a j : Perm (Fin n)) : ℤ) : ℚ) = (-1 : ℚ) ^ j := by
  -- Express `blockSwap a j` as the product of `j` disjoint transpositions
  have hprod : (Cone.blockSwap a j : Perm (Fin n)) =
      (List.ofFn fun i : Fin j =>
        Equiv.swap (⟨a + i.val, by omega⟩ : Fin n) ⟨a + j + i.val, by omega⟩).prod := by
    have hsw : ∀ (m : ℕ) (hm : m ≤ j) (x : Fin n),
        ((List.ofFn fun i : Fin m =>
          Equiv.swap (⟨a + i.val, by omega⟩ : Fin n) ⟨a + j + i.val, by omega⟩).prod) x =
        if h1 : a ≤ x.val ∧ x.val < a + m then ⟨x.val + j, by omega⟩
        else if h2 : a + j ≤ x.val ∧ x.val < a + j + m then ⟨x.val - j, by omega⟩
        else x := by
      intro m
      induction m with
      | zero =>
        intro _ x
        simp only [List.ofFn_zero, List.prod_nil, Perm.coe_one, id_eq, add_zero]
        have c1 : ¬(a ≤ x.val ∧ x.val < a) := by omega
        have c2 : ¬(a + j ≤ x.val ∧ x.val < a + j) := by omega
        simp [c1, c2]
      | succ m ih =>
        intro hm x
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
          Perm.mul_apply]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        set u : Fin n := ⟨a + m, by omega⟩
        set v : Fin n := ⟨a + j + m, by omega⟩
        by_cases hxu : x = u
        · subst hxu
          rw [Equiv.swap_apply_left]
          have c1 : ¬(a ≤ v.val ∧ v.val < a + m) := by simp [v]
          have c2 : ¬(a + j ≤ v.val ∧ v.val < a + j + m) := by simp [v]
          have c3 : a ≤ u.val ∧ u.val < a + (m + 1) := by simp [u]
          simp only [c1, c2, c3, dite_false]
          exact Fin.ext (by simp [u, v]; omega)
        · by_cases hxv : x = v
          · subst hxv
            rw [Equiv.swap_apply_right]
            have c1 : ¬(a ≤ u.val ∧ u.val < a + m) := by simp [u]
            have c2 : ¬(a + j ≤ u.val ∧ u.val < a + j + m) := by simp [u]; omega
            have c3 : ¬(a ≤ v.val ∧ v.val < a + (m + 1)) := by simp [v]; omega
            have c4 : a + j ≤ v.val ∧ v.val < a + j + (m + 1) := by simp [v]
            simp only [c1, c2, c3, c4, dite_false]
            exact Fin.ext (by simp [u, v]; omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
            have hne1 : x.val ≠ a + m := fun h' => hxu (Fin.ext h')
            have hne2 : x.val ≠ a + j + m := fun h' => hxv (Fin.ext h')
            by_cases h1 : a ≤ x.val ∧ x.val < a + m
            · have h1' : a ≤ x.val ∧ x.val < a + (m + 1) := by omega
              simp [h1, h1']
            · have h1' : ¬(a ≤ x.val ∧ x.val < a + (m + 1)) := by omega
              by_cases h2 : a + j ≤ x.val ∧ x.val < a + j + m
              · have h2' : a + j ≤ x.val ∧ x.val < a + j + (m + 1) := by omega
                simp [h1, h1', h2, h2']
              · have h2' : ¬(a + j ≤ x.val ∧ x.val < a + j + (m + 1)) := by omega
                simp [h1, h1', h2, h2']
    ext x
    rw [hsw j le_rfl x]
    change (Cone.blockSwapFun a j x).val = _
    unfold Cone.blockSwapFun
    by_cases h1 : a ≤ x.val ∧ x.val < a + j
    · have h1' : a ≤ x.val ∧ x.val < a + j ∧ x.val + j < n := ⟨h1.1, h1.2, by omega⟩
      simp [h1, h1']
    · have h1' : ¬(a ≤ x.val ∧ x.val < a + j ∧ x.val + j < n) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      simp [h1, h1']
  rw [hprod, map_list_prod]
  have hmap : List.map Perm.sign (List.ofFn fun i : Fin j =>
      Equiv.swap (⟨a + i.val, by omega⟩ : Fin n) ⟨a + j + i.val, by omega⟩) =
      List.replicate j (-1 : ℤˣ) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
      refine Perm.sign_swap fun heq => ?_
      have := Fin.mk.inj heq
      have hjpos : 0 < j := by simp at hi; omega
      omega
  rw [hmap, List.prod_replicate]
  simp

/-- The crossing number of `σ ∈ S_{k+p}` across the cut `k | p`. -/
private def crossNum (k p : ℕ) (σ : Perm (Fin (k + p))) : ℕ :=
  (Finset.univ.filter fun i : Fin (k + p) => i.val < k ∧ k ≤ (σ i).val).card

private theorem crossNum_le_left (k p : ℕ) (σ : Perm (Fin (k + p))) : crossNum k p σ ≤ k := by
  have hsub : (Finset.univ.filter fun i : Fin (k + p) => i.val < k ∧ k ≤ (σ i).val) ⊆
      (Finset.range k).attachFin (fun x hx => by have := Finset.mem_range.1 hx; omega) := by
    intro i hi; simp [(Finset.mem_filter.1 hi).2.1]
  have := Finset.card_le_card hsub
  simpa [crossNum] using this

/-- Extending a bijection between two equal-size subsets of a finite type to a permutation. -/
private theorem exists_perm_of_bijOn {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (f : A ≃ B) :
    ∃ π : Perm α, ∀ x : A, π x.1 = (f x).1 := by
  have hcard : (Finset.univ \ A).card = (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      show A.card = B.card from by simpa [Fintype.card_coe] using Fintype.card_congr f]
  have he : Nonempty ((Finset.univ \ A : Finset α) ≃ (Finset.univ \ B : Finset α)) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]; exact hcard
  obtain ⟨g⟩ := he
  let fn : α → α := fun x =>
    if hx : x ∈ A then (f ⟨x, hx⟩).1 else (g ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩⟩).1
  have hbij : Function.Bijective fn := by
    refine (Fintype.bijective_iff_injective_and_card fn).2 ⟨?_, rfl⟩
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [fn, hx, hy, dite_true] at hxy
      exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
    · simp only [fn, hx, hy, dite_true, dite_false] at hxy
      exact absurd (hxy ▸ (f ⟨x, hx⟩).2) (Finset.mem_sdiff.1 (g _).2).2
    · simp only [fn, hx, hy, dite_true, dite_false] at hxy
      exact absurd (hxy.symm ▸ (f ⟨y, hy⟩).2) (Finset.mem_sdiff.1 (g _).2).2
    · simp only [fn, hx, hy, dite_false] at hxy
      exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective fn hbij, fun x => ?_⟩
  change fn x.1 = (f x).1
  simp [fn, x.2]

/-- Double-coset decomposition of any `σ ∈ S_{k+p}` with crossing number `j ≤ k ≤ p`. -/
private theorem perm_doubleCoset_decomp {n a k p : ℕ} (h : a + (k + p) ≤ n) (hkp : k ≤ p)
    (σ : Perm (Fin (k + p))) :
    let j := crossNum k p σ
    ∃ (τ₁ τ₂ : Perm (Fin k)) (ρ₁ ρ₂ : Perm (Fin p)),
      segHom a (k + p) h σ =
        segHom a k (by omega) τ₁ * segHom (a + k) p (by omega) ρ₁ *
          Cone.blockSwap (a + k - j) j *
          segHom a k (by omega) τ₂ * segHom (a + k) p (by omega) ρ₂ := by
  intro j
  have hjk : j ≤ k := crossNum_le_left k p σ
  -- Step 1: pick `τ₂⁻¹ ∈ S_k` moving the `j` crossing indices of `[0, k)` to `[k - j, k)`
  let A : Finset (Fin k) := Finset.univ.filter fun x : Fin k => k ≤ (σ (Fin.castAdd p x)).val
  let Ktop : Finset (Fin k) := Finset.univ.filter fun x : Fin k => k - j ≤ x.val
  have hAcard : A.card = j := by
    change A.card = (Finset.univ.filter fun i : Fin (k + p) => i.val < k ∧ k ≤ (σ i).val).card
    refine Finset.card_bij (fun x _ => Fin.castAdd p x)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.1 hx).2⟩)
      (fun a _ b _ heq => Fin.castAdd_injective _ _ heq)
      (fun i hi => by
        have h1 := (Finset.mem_filter.1 hi).2
        refine ⟨⟨i.val, h1.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h1.2⟩,
          Fin.ext rfl⟩)
  have hKtop_card : Ktop.card = j := by
    have hf : Ktop = (Finset.Ico (k - j) k).attachFin (fun x hx => (Finset.mem_Ico.1 hx).2) := by
      ext x; simp [Ktop, Finset.mem_Ico]
    rw [hf, Finset.card_attachFin, Nat.card_Ico]; omega
  have heA : Nonempty (Ktop ≃ A) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hKtop_card, hAcard]
  obtain ⟨fA⟩ := heA
  obtain ⟨τ₂', hτ₂'⟩ := exists_perm_of_bijOn Ktop A fA
  -- Define `σ₁ = σ * (τ₂' × 1)` on `Fin (k + p)`
  let embL : Perm (Fin k) →* Perm (Fin (k + p)) := segHom 0 k (by omega)
  let embR : Perm (Fin p) →* Perm (Fin (k + p)) := segHom k p (by omega)
  let σ₁ : Perm (Fin (k + p)) := σ * embL τ₂'
  have hσ₁_hi : ∀ x : Fin k, k - j ≤ x.val → k ≤ (σ₁ (Fin.castAdd p x)).val := by
    intro x hx
    have hL : embL τ₂' (Fin.castAdd p x) = Fin.castAdd p (τ₂' x) := by
      have h1 := segHom_apply_seg (n := k + p) 0 k (by omega) τ₂' x
      have hx0 : (⟨0 + x.val, by omega⟩ : Fin (k + p)) = Fin.castAdd p x := Fin.ext (by simp)
      rw [hx0] at h1; exact Fin.ext (by simpa [embL] using congrArg Fin.val h1)
    simp only [σ₁, Perm.mul_apply, hL]
    have hxK : x ∈ Ktop := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [hτ₂' ⟨x, hxK⟩]
    exact (Finset.mem_filter.1 (fA ⟨x, hxK⟩).2).2
  have hσ₁_lo : ∀ x : Fin k, x.val < k - j → (σ₁ (Fin.castAdd p x)).val < k := by
    intro x hx
    have hL : embL τ₂' (Fin.castAdd p x) = Fin.castAdd p (τ₂' x) := by
      have h1 := segHom_apply_seg (n := k + p) 0 k (by omega) τ₂' x
      have hx0 : (⟨0 + x.val, by omega⟩ : Fin (k + p)) = Fin.castAdd p x := Fin.ext (by simp)
      rw [hx0] at h1; exact Fin.ext (by simpa [embL] using congrArg Fin.val h1)
    simp only [σ₁, Perm.mul_apply, hL]
    by_contra hge
    have hmemA : τ₂' x ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hge⟩
    let y := fA.symm ⟨τ₂' x, hmemA⟩
    have hy : τ₂' y.1 = τ₂' x := by rw [hτ₂' y]; simp [y]
    have hxy : y.1 = x := τ₂'.injective hy
    have := (Finset.mem_filter.1 y.2).2
    rw [hxy] at this; omega
  -- Step 2: pick `τ₁ ∈ S_k` agreeing with `σ₁` on `[0, k - j)`
  let Klo : Finset (Fin k) := Finset.univ.filter fun x : Fin k => x.val < k - j
  -- Build `fB` cleanly on the subtype `Klo`
  let fBfun : Klo → Fin k := fun x => ⟨(σ₁ (Fin.castAdd p x.1)).val, hσ₁_lo x.1 (Finset.mem_filter.1 x.2).2⟩
  have hfB_inj : Function.Injective fBfun := fun x y hxy => by
    have : σ₁ (Fin.castAdd p x.1) = σ₁ (Fin.castAdd p y.1) := Fin.ext (Fin.mk.inj hxy)
    exact Subtype.ext (Fin.castAdd_injective _ _ (σ₁.injective this))
  let Bset : Finset (Fin k) := Finset.univ.image fBfun
  let fB : Klo ≃ Bset :=
    Equiv.ofBijective (fun x => ⟨fBfun x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ⟨fun x y hxy => hfB_inj (Subtype.mk.inj hxy),
       fun y => by obtain ⟨x, _, hx⟩ := Finset.mem_image.1 y.2; exact ⟨x, Subtype.ext hx⟩⟩
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_of_bijOn Klo Bset fB
  -- Step 3: pick `ρ₁ ∈ S_p` mapping `[0, j)` to the image of `[k - j, k)` under `σ₁`
  let Plo : Finset (Fin p) := Finset.univ.filter fun r : Fin p => r.val < j
  let fCfun : Plo → Fin p := fun r =>
    ⟨(σ₁ ⟨k - j + r.1.val, by omega⟩).val - k, by
      have := (σ₁ ⟨k - j + r.1.val, by omega⟩).2; omega⟩
  have hfC_inj : Function.Injective fCfun := fun r s hrs => by
    have hr := (Finset.mem_filter.1 r.2).2
    have hs := (Finset.mem_filter.1 s.2).2
    have hr_hi := hσ₁_hi ⟨k - j + r.1.val, by omega⟩ (by simp)
    have hs_hi := hσ₁_hi ⟨k - j + s.1.val, by omega⟩ (by simp)
    have hval := Fin.mk.inj hrs
    have heq : σ₁ ⟨k - j + r.1.val, by omega⟩ = σ₁ ⟨k - j + s.1.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.castAdd_mk] at hr_hi hs_hi; omega)
    have h2 := Fin.mk.inj (σ₁.injective heq)
    exact Subtype.ext (Fin.ext (by omega))
  let Cset : Finset (Fin p) := Finset.univ.image fCfun
  let fC : Plo ≃ Cset :=
    Equiv.ofBijective (fun r => ⟨fCfun r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      ⟨fun r s hrs => hfC_inj (Subtype.mk.inj hrs),
       fun y => by obtain ⟨r, _, hr⟩ := Finset.mem_image.1 y.2; exact ⟨r, Subtype.ext hr⟩⟩
  obtain ⟨ρ₁, hρ₁⟩ := exists_perm_of_bijOn Plo Cset fC
  -- Step 4: `π = blockSwap (k - j) j * (embL τ₁⁻¹ * embR ρ₁⁻¹) * σ₁` fixes `[0, k)` pointwise
  let π : Perm (Fin (k + p)) := Cone.blockSwap (k - j) j * (embL τ₁⁻¹ * embR ρ₁⁻¹) * σ₁
  have hπ_fix : ∀ x : Fin (k + p), x.val < k → π x = x := by
    intro x hx
    simp only [π, Perm.mul_apply]
    by_cases hlo : x.val < k - j
    · have hxK : (⟨x.val, hx⟩ : Fin k) ∈ Klo := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩
      have h1 : σ₁ x = Fin.castAdd p (τ₁ ⟨x.val, hx⟩) := by
        have ht := hτ₁ ⟨⟨x.val, hx⟩, hxK⟩
        have hcast : Fin.castAdd p (⟨x.val, hx⟩ : Fin k) = x := Fin.ext rfl
        apply Fin.ext
        have hval : (τ₁ ⟨x.val, hx⟩).val = (σ₁ (Fin.castAdd p ⟨x.val, hx⟩)).val :=
          congrArg Fin.val ht
        rw [hcast] at hval
        exact hval.symm
      rw [h1]
      have hR : embR ρ₁⁻¹ (Fin.castAdd p (τ₁ ⟨x.val, hx⟩)) = Fin.castAdd p (τ₁ ⟨x.val, hx⟩) :=
        segHom_apply_not k p (by omega) ρ₁⁻¹ (by simp [InSeg])
      have hL : embL τ₁⁻¹ (Fin.castAdd p (τ₁ ⟨x.val, hx⟩)) = x := by
        have hseg := segHom_apply_seg (n := k + p) 0 k (by omega) τ₁⁻¹ (τ₁ ⟨x.val, hx⟩)
        have hx0 : (⟨0 + (τ₁ ⟨x.val, hx⟩).val, by omega⟩ : Fin (k + p)) =
            Fin.castAdd p (τ₁ ⟨x.val, hx⟩) := Fin.ext (by simp)
        rw [hx0] at hseg
        exact Fin.ext (by simpa [embL] using congrArg Fin.val hseg)
      rw [hR, hL]
      exact blockSwap_out x (Or.inl hlo)
    · set r : ℕ := x.val - (k - j) with hrdef
      have hrj : r < j := by omega
      have hrP : (⟨r, by omega⟩ : Fin p) ∈ Plo := Finset.mem_filter.2 ⟨Finset.mem_univ _, hrj⟩
      have hx_eq : x = ⟨k - j + r, by omega⟩ := Fin.ext (by simp [hrdef]; omega)
      have hx_hi := hσ₁_hi ⟨x.val, hx⟩ (by simp; omega)
      have h1 : σ₁ x = Fin.natAdd k (ρ₁ ⟨r, by omega⟩) := by
        have hr1 := hρ₁ ⟨⟨r, by omega⟩, hrP⟩
        apply Fin.ext
        have hval : (ρ₁ ⟨r, by omega⟩).val = (σ₁ ⟨k - j + r, by omega⟩).val - k :=
          congrArg Fin.val hr1
        simp only [Fin.val_natAdd]
        rw [hval, ← hx_eq]
        have hcast : Fin.castAdd p (⟨x.val, hx⟩ : Fin k) = x := Fin.ext rfl
        rw [hcast] at hx_hi
        omega
      rw [h1]
      have hR : embR ρ₁⁻¹ (Fin.natAdd k (ρ₁ ⟨r, by omega⟩)) = Fin.natAdd k ⟨r, by omega⟩ := by
        have hseg := segHom_apply_seg (n := k + p) k p (by omega) ρ₁⁻¹ (ρ₁ ⟨r, by omega⟩)
        have hx0 : (⟨k + (ρ₁ ⟨r, by omega⟩).val, by omega⟩ : Fin (k + p)) =
            Fin.natAdd k (ρ₁ ⟨r, by omega⟩) := Fin.ext rfl
        rw [hx0] at hseg
        exact Fin.ext (by simpa [embR] using congrArg Fin.val hseg)
      have hL : embL τ₁⁻¹ (Fin.natAdd k ⟨r, by omega⟩) = Fin.natAdd k ⟨r, by omega⟩ :=
        segHom_apply_not 0 k (by omega) τ₁⁻¹ (by simp [InSeg])
      rw [hR, hL]
      have hnat : Fin.natAdd k (⟨r, by omega⟩ : Fin p) = ⟨(k - j) + j + r, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hnat, blockSwap_new (a := k - j) (t := j) (by omega) r hrj]
      exact Fin.ext (by simp; omega)
  -- Restrict `π` to `Fin p` to get `ρ₂`
  have hπ_ge : ∀ y : Fin p, k ≤ (π (Fin.natAdd k y)).val := by
    intro y
    by_contra hlt
    have hlt' : (π (Fin.natAdd k y)).val < k := not_le.1 hlt
    have hfix := hπ_fix (π (Fin.natAdd k y)) hlt'
    have := π.injective hfix
    have hval := congrArg Fin.val this
    simp at hval; omega
  let ρ₂fun : Fin p → Fin p := fun y =>
    ⟨(π (Fin.natAdd k y)).val - k, by have := (π (Fin.natAdd k y)).2; omega⟩
  have hρ₂bij : Function.Bijective ρ₂fun := by
    refine (Fintype.bijective_iff_injective_and_card ρ₂fun).2 ⟨fun y₁ y₂ hy => ?_, rfl⟩
    have h1 := hπ_ge y₁
    have h2 := hπ_ge y₂
    have hval := Fin.mk.inj hy
    have heq : π (Fin.natAdd k y₁) = π (Fin.natAdd k y₂) := Fin.ext (by omega)
    exact Fin.natAdd_injective _ _ (π.injective heq)
  let ρ₂ : Perm (Fin p) := Equiv.ofBijective ρ₂fun hρ₂bij
  have hπ_eq : π = embR ρ₂ := by
    ext x
    by_cases hx : x.val < k
    · rw [hπ_fix x hx, segHom_apply_not k p (by omega) ρ₂ (by simp [InSeg]; omega)]
    · set y : Fin p := ⟨x.val - k, by omega⟩
      have hxy : x = Fin.natAdd k y := Fin.ext (by simp [y]; omega)
      rw [hxy]
      have hR := segHom_apply_seg (n := k + p) k p (by omega) ρ₂ y
      have hge := hπ_ge y
      have hval : (embR ρ₂ (Fin.natAdd k y)).val = k + (ρ₂ y).val := by
        have hx0 : (⟨k + y.val, by omega⟩ : Fin (k + p)) = Fin.natAdd k y := Fin.ext rfl
        rw [hx0] at hR
        simpa [embR] using congrArg Fin.val hR
      rw [hval]
      change (π (Fin.natAdd k y)).val = k + ((π (Fin.natAdd k y)).val - k)
      omega
  have hσ_eq : σ = embL τ₁ * embR ρ₁ * Cone.blockSwap (k - j) j * embL τ₂'⁻¹ * embR ρ₂ := by
    have h1 : σ₁ = embL τ₁ * embR ρ₁ * Cone.blockSwap (k - j) j * embR ρ₂ := by
      rw [← hπ_eq]
      simp only [π, ← mul_assoc]
      have hW2 : (Cone.blockSwap (k - j) j : Perm (Fin (k + p))) * Cone.blockSwap (k - j) j = 1 :=
        Cone.blockSwap_mul_self _ _
      have hcomm : embL τ₁ * embR ρ₁ * (embL τ₁⁻¹ * embR ρ₁⁻¹) = 1 := by
        have hc : embR ρ₁ * embL τ₁⁻¹ = embL τ₁⁻¹ * embR ρ₁ := by
          ext x
          by_cases hx : x.val < k
          · simp only [Perm.mul_apply, embL, embR]
            have h1 := segHom_apply_seg (n := k + p) 0 k (by omega) τ₁⁻¹ ⟨x.val, hx⟩
            have h2 : (⟨0 + x.val, by omega⟩ : Fin (k + p)) = x := Fin.ext (by simp)
            rw [h2] at h1
            rw [segHom_apply_not (n := k + p) k p (by omega) ρ₁ (show ¬InSeg k p x by simp [InSeg]; omega),
              h1, segHom_apply_not (n := k + p) k p (by omega) ρ₁ (by simp [InSeg])]
          · simp only [Perm.mul_apply, embL, embR]
            have h1 := segHom_apply_seg (n := k + p) k p (by omega) ρ₁ ⟨x.val - k, by omega⟩
            have h2 : (⟨k + (x.val - k), by omega⟩ : Fin (k + p)) = x := Fin.ext (by dsimp only; omega)
            rw [h2] at h1
            rw [segHom_apply_not (n := k + p) 0 k (by omega) τ₁⁻¹ (show ¬InSeg 0 k x by simp [InSeg]; omega),
              h1, segHom_apply_not (n := k + p) 0 k (by omega) τ₁⁻¹ (by simp [InSeg])]
        calc embL τ₁ * embR ρ₁ * (embL τ₁⁻¹ * embR ρ₁⁻¹)
            = embL τ₁ * (embR ρ₁ * embL τ₁⁻¹) * embR ρ₁⁻¹ := by group
          _ = embL τ₁ * (embL τ₁⁻¹ * embR ρ₁) * embR ρ₁⁻¹ := by rw [hc]
          _ = (embL τ₁ * embL τ₁⁻¹) * (embR ρ₁ * embR ρ₁⁻¹) := by group
          _ = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, map_one, one_mul]
      calc σ₁ = 1 * σ₁ := (one_mul _).symm
        _ = (embL τ₁ * embR ρ₁ * (embL τ₁⁻¹ * embR ρ₁⁻¹)) * σ₁ := by rw [hcomm]
        _ = embL τ₁ * embR ρ₁ * (1 * ((embL τ₁⁻¹ * embR ρ₁⁻¹) * σ₁)) := by group
        _ = embL τ₁ * embR ρ₁ * ((Cone.blockSwap (k - j) j * Cone.blockSwap (k - j) j) *
              ((embL τ₁⁻¹ * embR ρ₁⁻¹) * σ₁)) := by rw [hW2]
        _ = _ := by group
    have hc2 : embR ρ₂ * embL τ₂'⁻¹ = embL τ₂'⁻¹ * embR ρ₂ := by
      ext x
      by_cases hx : x.val < k
      · simp only [Perm.mul_apply, embL, embR]
        have h1 := segHom_apply_seg (n := k + p) 0 k (by omega) τ₂'⁻¹ ⟨x.val, hx⟩
        have h2 : (⟨0 + x.val, by omega⟩ : Fin (k + p)) = x := Fin.ext (by simp)
        rw [h2] at h1
        rw [segHom_apply_not (n := k + p) k p (by omega) ρ₂ (show ¬InSeg k p x by simp [InSeg]; omega),
          h1, segHom_apply_not (n := k + p) k p (by omega) ρ₂ (by simp [InSeg])]
      · simp only [Perm.mul_apply, embL, embR]
        have h1 := segHom_apply_seg (n := k + p) k p (by omega) ρ₂ ⟨x.val - k, by omega⟩
        have h2 : (⟨k + (x.val - k), by omega⟩ : Fin (k + p)) = x := Fin.ext (by dsimp only; omega)
        rw [h2] at h1
        rw [segHom_apply_not (n := k + p) 0 k (by omega) τ₂'⁻¹ (show ¬InSeg 0 k x by simp [InSeg]; omega),
          h1, segHom_apply_not (n := k + p) 0 k (by omega) τ₂'⁻¹ (by simp [InSeg])]
    calc σ = σ₁ * embL τ₂'⁻¹ := by simp only [σ₁, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = embL τ₁ * embR ρ₁ * Cone.blockSwap (k - j) j * (embR ρ₂ * embL τ₂'⁻¹) := by rw [h1]; group
      _ = embL τ₁ * embR ρ₁ * Cone.blockSwap (k - j) j * embL τ₂'⁻¹ * embR ρ₂ := by rw [hc2]; group
  -- Push the identity from `S_{k+p}` into `S_n` via `segHom a (k + p) h`
  refine ⟨τ₁, τ₂'⁻¹, ρ₁, ρ₂, ?_⟩
  rw [hσ_eq, map_mul, map_mul, map_mul, map_mul]
  have hcompL : ∀ τ : Perm (Fin k), segHom a (k + p) h (embL τ) = segHom a k (by omega) τ := by
    intro τ; ext x
    by_cases hx : InSeg a k x
    · have hxa : a ≤ x.val ∧ x.val < a + k := hx
      have h1 := segHom_apply_seg (n := n) a (k + p) h (embL τ) ⟨x.val - a, by omega⟩
      have h2 := segHom_apply_seg (n := n) a k (by omega) τ ⟨x.val - a, by omega⟩
      have h3 := segHom_apply_seg (n := k + p) 0 k (by omega) τ ⟨x.val - a, by omega⟩
      have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      rw [hx1] at h1 h2
      rw [h1, h2]
      have hx0 : (⟨0 + (x.val - a), by omega⟩ : Fin (k + p)) = ⟨x.val - a, by omega⟩ := Fin.ext (by simp)
      rw [hx0] at h3
      have h3' : (embL τ ⟨x.val - a, by omega⟩).val = (τ ⟨x.val - a, by omega⟩).val := by
        simpa [embL] using congrArg Fin.val h3
      dsimp only; rw [h3']
    · by_cases hx2 : InSeg a (k + p) x
      · have hx2' : a ≤ x.val ∧ x.val < a + (k + p) := hx2
        have h1 := segHom_apply_seg (n := n) a (k + p) h (embL τ) ⟨x.val - a, by omega⟩
        have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
        rw [hx1] at h1
        rw [h1, segHom_apply_not a k (by omega) τ hx]
        dsimp only
        rw [segHom_apply_not (n := k + p) 0 k (by omega) τ (by simp [InSeg] at hx ⊢; omega)]
        dsimp only; omega
      · rw [segHom_apply_not a (k + p) h _ hx2, segHom_apply_not a k (by omega) _ hx]
  have hcompR : ∀ ρ : Perm (Fin p), segHom a (k + p) h (embR ρ) = segHom (a + k) p (by omega) ρ := by
    intro ρ; ext x
    by_cases hx : InSeg (a + k) p x
    · have hxa : a + k ≤ x.val ∧ x.val < a + k + p := hx
      have h1 := segHom_apply_seg (n := n) a (k + p) h (embR ρ) ⟨x.val - a, by omega⟩
      have h2 := segHom_apply_seg (n := n) (a + k) p (by omega) ρ ⟨x.val - (a + k), by omega⟩
      have h3 := segHom_apply_seg (n := k + p) k p (by omega) ρ ⟨x.val - (a + k), by omega⟩
      have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      have hx2 : (⟨a + k + (x.val - (a + k)), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      have hx3 : (⟨k + (x.val - (a + k)), by omega⟩ : Fin (k + p)) = ⟨x.val - a, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hx1] at h1; rw [hx2] at h2; rw [hx3] at h3
      rw [h1, h2]
      have h3' : (embR ρ ⟨x.val - a, by omega⟩).val = k + (ρ ⟨x.val - (a + k), by omega⟩).val :=
        congrArg Fin.val h3
      dsimp only; rw [h3']; omega
    · by_cases hx2 : InSeg a (k + p) x
      · have hx2' : a ≤ x.val ∧ x.val < a + (k + p) := hx2
        have h1 := segHom_apply_seg a (k + p) h (embR ρ) ⟨x.val - a, by omega⟩
        have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
        rw [hx1] at h1
        rw [h1, segHom_apply_not (a + k) p (by omega) ρ hx]
        dsimp only
        rw [segHom_apply_not k p (by omega) ρ (by simp [InSeg] at hx ⊢; omega)]
        dsimp only; omega
      · rw [segHom_apply_not a (k + p) h _ hx2, segHom_apply_not (a + k) p (by omega) _ hx]
  have hcompW : segHom a (k + p) h (Cone.blockSwap (k - j) j) = Cone.blockSwap (a + k - j) j := by
    ext x
    by_cases hx : InSeg a (k + p) x
    · have hx' : a ≤ x.val ∧ x.val < a + (k + p) := hx
      have h1 := segHom_apply_seg a (k + p) h (Cone.blockSwap (k - j) j)
        ⟨x.val - a, by omega⟩
      have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      rw [hx1] at h1; rw [h1]
      change a + (Cone.blockSwapFun (k - j) j ⟨x.val - a, by omega⟩).val =
        (Cone.blockSwapFun (a + k - j) j x).val
      unfold Cone.blockSwapFun
      dsimp only
      split_ifs <;> dsimp only <;> omega
    · rw [segHom_apply_not a (k + p) h _ hx, blockSwap_out x (by simp [InSeg] at hx; omega)]
  rw [hcompL, hcompR, hcompW, hcompL, hcompR]

/-- The number of permutations in `S_{k+p}` with crossing number `j` is `C(k, j) C(p, j) k! p!`. -/
private theorem card_crossNum (k p j : ℕ) (hjk : j ≤ k) (hjp : j ≤ p) :
    (Finset.univ.filter fun σ : Perm (Fin (k + p)) => crossNum k p σ = j).card =
      k.choose j * p.choose j * k.factorial * p.factorial := by
  -- Fiber over `(A, B, T)` where `A ⊆ Fin k` (`|A| = j`), `B ⊆ Fin p` (`|B| = j`), `T ⊆ Fin k` (`|T| = k - j`)
  let Aof : Perm (Fin (k + p)) → Finset (Fin k) := fun σ =>
    Finset.univ.filter fun x : Fin k => k ≤ (σ (Fin.castAdd p x)).val
  let Bof : Perm (Fin (k + p)) → Finset (Fin p) := fun σ =>
    Finset.univ.filter fun y : Fin p => (σ⁻¹ (Fin.natAdd k y)).val < k
  let Tof : Perm (Fin (k + p)) → Finset (Fin k) := fun σ =>
    Finset.univ.filter fun x : Fin k => (σ⁻¹ (Fin.castAdd p x)).val < k
  have hAcard : ∀ σ, (Aof σ).card = crossNum k p σ := fun σ => by
    unfold Aof crossNum
    refine Finset.card_bij (fun x _ => Fin.castAdd p x)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.1 hx).2⟩)
      (fun a _ b _ h => Fin.castAdd_injective _ _ h)
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.1 hi).2.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hi).2.2⟩, Fin.ext rfl⟩)
  have hBcard : ∀ σ, (Bof σ).card = crossNum k p σ := fun σ => by
    rw [← hAcard σ]
    refine Finset.card_bij
      (fun y hy => ⟨(σ⁻¹ (Fin.natAdd k y)).val, (Finset.mem_filter.1 hy).2⟩)
      (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have h1 : Fin.castAdd p ⟨(σ⁻¹ (Fin.natAdd k y)).val, (Finset.mem_filter.1 hy).2⟩ = σ⁻¹ (Fin.natAdd k y) :=
          Fin.ext rfl
        rw [h1]; simp⟩)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 : σ⁻¹ (Fin.natAdd k y₁) = σ⁻¹ (Fin.natAdd k y₂) := Fin.ext (Fin.mk.inj heq)
        exact Fin.natAdd_injective _ _ (σ⁻¹.injective h1))
      (fun x hx => by
        have hge := (Finset.mem_filter.1 hx).2
        have hltp : (σ (Fin.castAdd p x)).val - k < p := by have := (σ (Fin.castAdd p x)).2; omega
        refine ⟨⟨(σ (Fin.castAdd p x)).val - k, hltp⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h1 : Fin.natAdd k (⟨(σ (Fin.castAdd p x)).val - k, hltp⟩ : Fin p) =
              σ (Fin.castAdd p x) := Fin.ext (by simp; omega)
          rw [h1]; simp [x.2]
        · apply Fin.ext
          have h1 : Fin.natAdd k (⟨(σ (Fin.castAdd p x)).val - k, hltp⟩ : Fin p) =
              σ (Fin.castAdd p x) := Fin.ext (by simp; omega)
          change (σ⁻¹ (Fin.natAdd k ⟨(σ (Fin.castAdd p x)).val - k, hltp⟩)).val = x.val
          rw [h1]; simp)
  have hTcard : ∀ σ, (Tof σ).card = k - crossNum k p σ := fun σ => by
    have hcomp : (Finset.univ \ Aof σ).card = k - crossNum k p σ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAcard]
    rw [← hcomp]
    refine Finset.card_bij
      (fun x hx => ⟨(σ⁻¹ (Fin.castAdd p x)).val, (Finset.mem_filter.1 hx).2⟩)
      (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmA => by
        have h1 := (Finset.mem_filter.1 hmA).2
        have h2 : Fin.castAdd p ⟨(σ⁻¹ (Fin.castAdd p x)).val, (Finset.mem_filter.1 hx).2⟩ =
            σ⁻¹ (Fin.castAdd p x) := Fin.ext rfl
        rw [h2] at h1
        have := x.2; simp at h1; omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => Fin.castAdd_injective _ _ (σ⁻¹.injective (Fin.ext (Fin.mk.inj heq))))
      (fun x hx => by
        have hlt : (σ (Fin.castAdd p x)).val < k := by
          have := (Finset.mem_sdiff.1 hx).2
          simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          exact this
        refine ⟨⟨(σ (Fin.castAdd p x)).val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h1 : Fin.castAdd p ⟨(σ (Fin.castAdd p x)).val, hlt⟩ = σ (Fin.castAdd p x) := Fin.ext rfl
          rw [h1]; simp [x.2]
        · apply Fin.ext
          have h1 : Fin.castAdd p ⟨(σ (Fin.castAdd p x)).val, hlt⟩ = σ (Fin.castAdd p x) := Fin.ext rfl
          change (σ⁻¹ (Fin.castAdd p ⟨(σ (Fin.castAdd p x)).val, hlt⟩)).val = x.val
          rw [h1]; simp)
  let tri : Perm (Fin (k + p)) → Finset (Fin k) × Finset (Fin p) × Finset (Fin k) :=
    fun σ => (Aof σ, Bof σ, Tof σ)
  let base : Finset (Finset (Fin k) × Finset (Fin p) × Finset (Fin k)) :=
    (Finset.univ.powersetCard j) ×ˢ ((Finset.univ.powersetCard j) ×ˢ (Finset.univ.powersetCard (k - j)))
  rw [Finset.card_eq_sum_card_fiberwise (f := tri) (t := base) fun σ hσ => by
    have hcr : crossNum k p σ = j := (Finset.mem_filter.1 hσ).2
    exact Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (hAcard σ).trans hcr⟩,
      Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (hBcard σ).trans hcr⟩,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (hTcard σ).trans (by rw [hcr])⟩⟩⟩]
  have hfib : ∀ q ∈ base,
      ((Finset.univ.filter fun σ : Perm (Fin (k + p)) => crossNum k p σ = j).filter
        fun σ => tri σ = q).card = j.factorial * (k - j).factorial * p.factorial := by
    rintro ⟨A, B, T⟩ hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    obtain ⟨h2a, h2b⟩ := Finset.mem_product.1 h2
    have hA := (Finset.mem_powersetCard.1 h1).2
    have hB := (Finset.mem_powersetCard.1 h2a).2
    have hT := (Finset.mem_powersetCard.1 h2b).2
    have hAc : (Finset.univ \ A : Finset (Fin k)).card = k - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
    have hTc : (Finset.univ \ T : Finset (Fin k)).card = j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]; omega
    have hBc : (Finset.univ \ B : Finset (Fin p)).card = p - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB]
    -- Target type `(A ≃ B) × ((univ \ A) ≃ T) × (Fin p ≃ (univ \ T) ⊕ (univ \ B))`
    let Target := (A ≃ B) × ((Finset.univ \ A : Finset (Fin k)) ≃ T) ×
      (Fin p ≃ (Finset.univ \ T : Finset (Fin k)) ⊕ (Finset.univ \ B : Finset (Fin p)))
    have hTgt_card : Fintype.card Target = j.factorial * (k - j).factorial * p.factorial := by
      simp only [Target, Fintype.card_prod]
      have c1 : Fintype.card (A ≃ B) = j.factorial := by
        have : Nonempty (A ≃ B) := by rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hA, hB]
        obtain ⟨e⟩ := this
        rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl B)), Fintype.card_perm, Fintype.card_coe, hB]
      have c2 : Fintype.card ((Finset.univ \ A : Finset (Fin k)) ≃ T) = (k - j).factorial := by
        have : Nonempty ((Finset.univ \ A : Finset (Fin k)) ≃ T) := by
          rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hAc, hT]
        obtain ⟨e⟩ := this
        rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl T)), Fintype.card_perm, Fintype.card_coe, hT]
      have c3 : Fintype.card (Fin p ≃ (Finset.univ \ T : Finset (Fin k)) ⊕ (Finset.univ \ B : Finset (Fin p))) = p.factorial := by
        have : Nonempty (Fin p ≃ (Finset.univ \ T : Finset (Fin k)) ⊕ (Finset.univ \ B : Finset (Fin p))) := by
          rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hTc, hBc]; omega
        obtain ⟨e⟩ := this
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin p)) e.symm), Fintype.card_perm, Fintype.card_fin]
      rw [c1, c2, c3, mul_assoc]
    rw [← hTgt_card, ← Finset.card_univ]
    -- Factor out the 3 components of the fiber map cleanly to avoid `isDefEq` overhead
    let mkF1 (σ : Perm (Fin (k + p))) (hAσ : Aof σ = A) (hBσ : Bof σ = B) : A ≃ B :=
      Equiv.ofBijective
        (fun x : A =>
          have hxA : x.1 ∈ Aof σ := hAσ.symm ▸ x.2
          have hge : k ≤ (σ (Fin.castAdd p x.1)).val := (Finset.mem_filter.1 hxA).2
          have hltp : (σ (Fin.castAdd p x.1)).val - k < p := by
            have := (σ (Fin.castAdd p x.1)).2; omega
          ⟨⟨(σ (Fin.castAdd p x.1)).val - k, hltp⟩, by
            have hmem : (⟨(σ (Fin.castAdd p x.1)).val - k, hltp⟩ : Fin p) ∈ Bof σ := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              have he : Fin.natAdd k (⟨(σ (Fin.castAdd p x.1)).val - k, hltp⟩ : Fin p) =
                  σ (Fin.castAdd p x.1) := Fin.ext (by simp; omega)
              rw [he]; simp [x.1.2]
            rw [← hBσ]; exact hmem⟩)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
          have hxA : k ≤ (σ (Fin.castAdd p x.1)).val := (Finset.mem_filter.1 (show x.1 ∈ Aof σ by rw [hAσ]; exact x.2)).2
          have hyA : k ≤ (σ (Fin.castAdd p y.1)).val := (Finset.mem_filter.1 (show y.1 ∈ Aof σ by rw [hAσ]; exact y.2)).2
          have hval : (σ (Fin.castAdd p x.1)).val - k = (σ (Fin.castAdd p y.1)).val - k :=
            Fin.mk.inj (Subtype.mk.inj hxy)
          exact Subtype.ext (Fin.castAdd_injective _ _ (σ.injective (Fin.ext (by omega)))),
          by rw [Fintype.card_coe, Fintype.card_coe, hA, hB]⟩)
    let mkF2 (σ : Perm (Fin (k + p))) (hAσ : Aof σ = A) (hTσ : Tof σ = T) :
        (Finset.univ \ A : Finset (Fin k)) ≃ T :=
      Equiv.ofBijective
        (fun x => ⟨⟨(σ (Fin.castAdd p x.1)).val, by
          have hna : x.1 ∉ Aof σ := hAσ ▸ (Finset.mem_sdiff.1 x.2).2
          simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hna; exact hna⟩, by
          have hna : x.1 ∉ Aof σ := hAσ ▸ (Finset.mem_sdiff.1 x.2).2
          simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hna
          have hmem : (⟨(σ (Fin.castAdd p x.1)).val, hna⟩ : Fin k) ∈ Tof σ := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have he : Fin.castAdd p ⟨(σ (Fin.castAdd p x.1)).val, hna⟩ = σ (Fin.castAdd p x.1) := Fin.ext rfl
            rw [he]; simp [x.1.2]
          exact hTσ ▸ hmem⟩)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy =>
          Subtype.ext (Fin.castAdd_injective _ _ (σ.injective (Fin.ext (Fin.mk.inj (Subtype.mk.inj hxy))))),
          by rw [Fintype.card_coe, Fintype.card_coe, hAc, hT]⟩)
    let mkF3 (σ : Perm (Fin (k + p))) (hBσ : Bof σ = B) (hTσ : Tof σ = T) :
        Fin p ≃ (Finset.univ \ T : Finset (Fin k)) ⊕ (Finset.univ \ B : Finset (Fin p)) :=
      Equiv.ofBijective
        (fun y : Fin p =>
          if hy : (σ (Fin.natAdd k y)).val < k then
            Sum.inl ⟨⟨(σ (Fin.natAdd k y)).val, hy⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmT => by
              have hmT' : (⟨(σ (Fin.natAdd k y)).val, hy⟩ : Fin k) ∈ Tof σ := hTσ.symm ▸ hmT
              have hlt := (Finset.mem_filter.1 hmT').2
              have he : Fin.castAdd p ⟨(σ (Fin.natAdd k y)).val, hy⟩ = σ (Fin.natAdd k y) := Fin.ext rfl
              rw [he] at hlt; simp at hlt⟩⟩
          else
            Sum.inr ⟨⟨(σ (Fin.natAdd k y)).val - k, by have := (σ (Fin.natAdd k y)).2; omega⟩,
              Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmB => by
                have hmB' := (Finset.mem_filter.1 (hBσ.symm ▸ hmB)).2
                have hltp : (σ (Fin.natAdd k y)).val - k < p := by have := (σ (Fin.natAdd k y)).2; omega
                have he : Fin.natAdd k (⟨(σ (Fin.natAdd k y)).val - k, hltp⟩ : Fin p) =
                    σ (Fin.natAdd k y) := Fin.ext (by simp; omega)
                rw [he] at hmB'; simp at hmB'⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun y₁ y₂ hy => by
          by_cases h1 : (σ (Fin.natAdd k y₁)).val < k <;> by_cases h2 : (σ (Fin.natAdd k y₂)).val < k
          · simp only [h1, h2, dite_true, Sum.inl.injEq, Subtype.mk.injEq, Fin.mk.injEq] at hy
            exact Fin.natAdd_injective _ _ (σ.injective (Fin.ext hy))
          · simp [h1, h2] at hy
          · simp [h1, h2] at hy
          · simp only [h1, h2, dite_false, Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq] at hy
            exact Fin.natAdd_injective _ _ (σ.injective (Fin.ext (by omega))),
          by rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hTc, hBc]; omega⟩)
    refine Finset.card_bij
      (fun σ hσ =>
        have htri : tri σ = (A, B, T) := (Finset.mem_filter.1 hσ).2
        ((mkF1 σ (congrArg Prod.fst htri) (congrArg (fun p => p.2.1) htri),
          mkF2 σ (congrArg Prod.fst htri) (congrArg (fun p => p.2.2) htri),
          mkF3 σ (congrArg (fun p => p.2.1) htri) (congrArg (fun p => p.2.2) htri)) : Target))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have htri1 : tri σ₁ = (A, B, T) := (Finset.mem_filter.1 hσ₁).2
      have htri2 : tri σ₂ = (A, B, T) := (Finset.mem_filter.1 hσ₂).2
      have hA1 : Aof σ₁ = A := congrArg Prod.fst htri1
      have hA2 : Aof σ₂ = A := congrArg Prod.fst htri2
      have he1 := congrArg Prod.fst heq
      have he2 := congrArg (fun p => p.2.1) heq
      have he3 := congrArg (fun p => p.2.2) heq
      apply Equiv.ext; intro x
      by_cases hx : x.val < k
      · set u : Fin k := ⟨x.val, hx⟩
        have hxu : x = Fin.castAdd p u := Fin.ext rfl
        rw [hxu]
        by_cases hu : u ∈ A
        · have h1 := (Finset.mem_filter.1 (hA1.symm ▸ hu)).2
          have h2 := (Finset.mem_filter.1 (hA2.symm ▸ hu)).2
          have hval : (σ₁ (Fin.castAdd p u)).val - k = (σ₂ (Fin.castAdd p u)).val - k :=
            Fin.mk.inj (Subtype.mk.inj (congrArg (fun (e : A ≃ B) => e ⟨u, hu⟩) he1))
          exact Fin.ext (by omega)
        · have hval : (σ₁ (Fin.castAdd p u)).val = (σ₂ (Fin.castAdd p u)).val :=
            Fin.mk.inj (Subtype.mk.inj (congrArg (fun (e : (Finset.univ \ A : Finset (Fin k)) ≃ T) =>
              e ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu⟩⟩) he2))
          exact Fin.ext hval
      · set y : Fin p := ⟨x.val - k, by omega⟩
        have hxy : x = Fin.natAdd k y := Fin.ext (by simp [y]; omega)
        rw [hxy]
        have h3 := congrArg (fun (e : Fin p ≃ (Finset.univ \ T : Finset (Fin k)) ⊕ (Finset.univ \ B : Finset (Fin p))) => e y) he3
        change (if h1 : (σ₁ (Fin.natAdd k y)).val < k then _ else _) =
          (if h2 : (σ₂ (Fin.natAdd k y)).val < k then _ else _) at h3
        by_cases h1 : (σ₁ (Fin.natAdd k y)).val < k <;> by_cases h2 : (σ₂ (Fin.natAdd k y)).val < k
        · simp only [h1, h2, dite_true, Sum.inl.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h3
          exact Fin.ext h3
        · simp [h1, h2] at h3
        · simp [h1, h2] at h3
        · simp only [h1, h2, dite_false, Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h3
          exact Fin.ext (by omega)
    · rintro ⟨f1, f2, f3⟩ _
      let fn : Fin (k + p) → Fin (k + p) := fun x =>
        if hx : x.val < k then
          if hu : (⟨x.val, hx⟩ : Fin k) ∈ A then Fin.natAdd k (f1 ⟨⟨x.val, hx⟩, hu⟩).1
          else Fin.castAdd p (f2 ⟨⟨x.val, hx⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu⟩⟩).1
        else
          match f3 ⟨x.val - k, by omega⟩ with
          | Sum.inl t => Fin.castAdd p t.1
          | Sum.inr b => Fin.natAdd k b.1
      have hfn_bij : Function.Bijective fn := by
        refine (Fintype.bijective_iff_injective_and_card fn).2 ⟨?_, rfl⟩
        intro x y hxy
        by_cases hx : x.val < k <;> by_cases hy : y.val < k
        · by_cases hux : (⟨x.val, hx⟩ : Fin k) ∈ A <;> by_cases huy : (⟨y.val, hy⟩ : Fin k) ∈ A
          · simp only [fn, hx, hy, hux, huy, dite_true] at hxy
            have := congrArg (fun a : A => a.1.val) (f1.injective (Subtype.ext (Fin.natAdd_injective _ _ hxy)))
            exact Fin.ext this
          · simp only [fn, hx, hy, hux, huy, dite_true, dite_false] at hxy
            have := congrArg Fin.val hxy; simp at this; omega
          · simp only [fn, hx, hy, hux, huy, dite_true, dite_false] at hxy
            have := congrArg Fin.val hxy; simp at this; omega
          · simp only [fn, hx, hy, hux, huy, dite_true, dite_false] at hxy
            have := congrArg (fun a : (Finset.univ \ A : Finset (Fin k)) => a.1.val)
              (f2.injective (Subtype.ext (Fin.castAdd_injective _ _ hxy)))
            exact Fin.ext this
        · simp only [fn, hx, hy, dite_true, dite_false] at hxy
          cases h3 : f3 ⟨y.val - k, by omega⟩ with
          | inl t =>
            rw [h3] at hxy
            split_ifs at hxy with hux
            · have := congrArg Fin.val hxy; simp at this; omega
            · have := Fin.castAdd_injective _ _ hxy
              exact absurd (this ▸ (f2 _).2) (Finset.mem_sdiff.1 t.2).2
          | inr b =>
            rw [h3] at hxy
            split_ifs at hxy with hux
            · have := Fin.natAdd_injective _ _ hxy
              exact absurd (this ▸ (f1 _).2) (Finset.mem_sdiff.1 b.2).2
            · have := congrArg Fin.val hxy; simp at this; omega
        · simp only [fn, hx, hy, dite_true, dite_false] at hxy
          cases h3 : f3 ⟨x.val - k, by omega⟩ with
          | inl t =>
            rw [h3] at hxy
            split_ifs at hxy with huy
            · have := congrArg Fin.val hxy; simp at this; omega
            · have := Fin.castAdd_injective _ _ hxy
              exact absurd (this.symm ▸ (f2 _).2) (Finset.mem_sdiff.1 t.2).2
          | inr b =>
            rw [h3] at hxy
            split_ifs at hxy with huy
            · have := Fin.natAdd_injective _ _ hxy
              exact absurd (this.symm ▸ (f1 _).2) (Finset.mem_sdiff.1 b.2).2
            · have := congrArg Fin.val hxy; simp at this; omega
        · simp only [fn, hx, hy, dite_false] at hxy
          cases h3x : f3 ⟨x.val - k, by omega⟩ with
          | inl tx =>
            cases h3y : f3 ⟨y.val - k, by omega⟩ with
            | inl ty =>
              rw [h3x, h3y] at hxy
              have ht : tx = ty := Subtype.ext (Fin.castAdd_injective _ _ hxy)
              have := f3.injective (h3x.trans (ht ▸ h3y.symm))
              exact Fin.ext (by have := Fin.mk.inj this; omega)
            | inr by_ =>
              rw [h3x, h3y] at hxy; have := congrArg Fin.val hxy; simp at this; omega
          | inr bx =>
            cases h3y : f3 ⟨y.val - k, by omega⟩ with
            | inl ty =>
              rw [h3x, h3y] at hxy; have := congrArg Fin.val hxy; simp at this; omega
            | inr by_ =>
              rw [h3x, h3y] at hxy
              have hb : bx = by_ := Subtype.ext (Fin.natAdd_injective _ _ hxy)
              have := f3.injective (h3x.trans (hb ▸ h3y.symm))
              exact Fin.ext (by have := Fin.mk.inj this; omega)
      let σ : Perm (Fin (k + p)) := Equiv.ofBijective fn hfn_bij
      have hAσ : Aof σ = A := by
        ext u
        simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and]
        change k ≤ (fn (Fin.castAdd p u)).val ↔ u ∈ A
        simp only [fn, Fin.val_castAdd, u.2, dite_true]
        split_ifs with hu <;> simp [hu]
      have hBσ : Bof σ = B := by
        ext y
        simp only [Bof, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          set i := σ⁻¹ (Fin.natAdd k y)
          have hi : σ i = Fin.natAdd k y := by simp [i]
          change fn i = Fin.natAdd k y at hi
          simp only [fn, hlt, dite_true] at hi
          split_ifs at hi with hu
          · have := Fin.natAdd_injective _ _ hi
            rw [← this]; exact (f1 _).2
          · have := congrArg Fin.val hi; simp at this; omega
        · intro hyB
          let x := f1.symm ⟨y, hyB⟩
          have hσx : σ (Fin.castAdd p x.1) = Fin.natAdd k y := by
            change fn (Fin.castAdd p x.1) = _
            simp only [fn, Fin.val_castAdd, x.1.2, x.2, dite_true]
            simp [x]
          have hinv : σ⁻¹ (Fin.natAdd k y) = Fin.castAdd p x.1 := by
            rw [← hσx]; simp
          rw [hinv]; exact x.1.2
      have hTσ : Tof σ = T := by
        ext u
        simp only [Tof, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          set i := σ⁻¹ (Fin.castAdd p u)
          have hi : σ i = Fin.castAdd p u := by simp [i]
          change fn i = Fin.castAdd p u at hi
          simp only [fn, hlt, dite_true] at hi
          split_ifs at hi with hu
          · have := congrArg Fin.val hi; simp at this; omega
          · have := Fin.castAdd_injective _ _ hi
            rw [← this]; exact (f2 _).2
        · intro huT
          let x := f2.symm ⟨u, huT⟩
          have hσx : σ (Fin.castAdd p x.1) = Fin.castAdd p u := by
            change fn (Fin.castAdd p x.1) = _
            simp only [fn, Fin.val_castAdd, x.1.2, (Finset.mem_sdiff.1 x.2).2, dite_true, dite_false]
            simp [x]
          have hinv : σ⁻¹ (Fin.castAdd p u) = Fin.castAdd p x.1 := by
            rw [← hσx]; simp
          rw [hinv]; exact x.1.2
      have hcr : crossNum k p σ = j := by rw [← hAcard σ, hAσ, hA]
      refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hcr⟩,
        Prod.ext hAσ (Prod.ext hBσ hTσ)⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · apply Equiv.ext; intro x; apply Subtype.ext; apply Fin.ext
        change (fn (Fin.castAdd p x.1)).val - k = (f1 x).1.val
        simp [fn, x.1.2, x.2]
      · apply Equiv.ext; intro x; apply Subtype.ext; apply Fin.ext
        change (fn (Fin.castAdd p x.1)).val = (f2 x).1.val
        simp [fn, x.1.2, (Finset.mem_sdiff.1 x.2).2]
      · apply Equiv.ext; intro y
        have hfn : σ (Fin.natAdd k y) = match f3 y with
            | Sum.inl t => Fin.castAdd p t.1
            | Sum.inr b => Fin.natAdd k b.1 := by
          change fn (Fin.natAdd k y) = _
          simp only [fn, Fin.val_natAdd, show ¬(k + y.val < k) by omega, dite_false]
          have hy_sub : (⟨k + y.val - k, by omega⟩ : Fin p) = y := Fin.ext (by simp)
          rw [hy_sub]
        change (if h1 : (σ (Fin.natAdd k y)).val < k then _ else _) = f3 y
        cases h3 : f3 y with
        | inl t =>
          have hv : (σ (Fin.natAdd k y)).val = t.1.val := by rw [hfn, h3]; rfl
          have hlt : (σ (Fin.natAdd k y)).val < k := by rw [hv]; exact t.1.2
          simp only [hlt, dite_true, Sum.inl.injEq]
          exact Subtype.ext (Fin.ext hv)
        | inr b =>
          have hv : (σ (Fin.natAdd k y)).val = k + b.1.val := by rw [hfn, h3]; rfl
          have hge : ¬(σ (Fin.natAdd k y)).val < k := by rw [hv]; omega
          simp only [hge, dite_false, Sum.inr.injEq]
          exact Subtype.ext (Fin.ext (by dsimp only; omega))
  rw [Finset.sum_congr rfl hfib, Finset.sum_const]
  simp only [base, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hck := Nat.choose_mul_factorial_mul_factorial hjk
  have hsym : k.choose (k - j) = k.choose j := Nat.choose_symm hjk
  rw [hsym]
  calc k.choose j * (p.choose j * k.choose j) * (j.factorial * (k - j).factorial * p.factorial)
      = k.choose j * p.choose j * (k.choose j * j.factorial * (k - j).factorial) * p.factorial := by ring
    _ = k.choose j * p.choose j * k.factorial * p.factorial := by rw [hck]

/-- **Double-coset expansion of `SQ a (k + p)`** in the seminormal representation. -/
private theorem SQ_doubleCoset {n a k p : ℕ} {μ : YoungDiagram} (h : a + (k + p) ≤ n) (hkp : k ≤ p) :
    (((k + p).choose k : ℚ)) •
      (SQ (μ := μ) a k (by omega) * SQ (a + k) p (by omega) * SQ a (k + p) h *
        SQ a k (by omega) * SQ (a + k) p (by omega)) =
    ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℚ) ^ j * (k.choose j : ℚ) * (p.choose j : ℚ)) •
        (SQ a k (by omega) * SQ (a + k) p (by omega) * rep n μ (Cone.blockSwap (a + k - j) j) *
          SQ a k (by omega) * SQ (a + k) p (by omega)) := by
  have hcomm_LR : ∀ (τ : Perm (Fin k)) (ρ : Perm (Fin p)),
      segHom (n := n) a k (by omega) τ * segHom (n := n) (a + k) p (by omega) ρ =
        segHom (n := n) (a + k) p (by omega) ρ * segHom (n := n) a k (by omega) τ := by
    intro τ ρ; ext x
    by_cases h1 : InSeg a k x
    · have h1' : a ≤ x.val ∧ x.val < a + k := h1
      have h2 : ¬ InSeg (a + k) p x := by simp [InSeg]; omega
      simp only [Perm.mul_apply]
      rw [segHom_apply_not _ _ _ ρ h2]
      have hs := segHom_apply_seg (n := n) a k (by omega) τ ⟨x.val - a, by omega⟩
      have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      rw [hx1] at hs; rw [hs, segHom_apply_not _ _ _ ρ (by simp [InSeg])]
    · by_cases h2 : InSeg (a + k) p x
      · have h2' : a + k ≤ x.val ∧ x.val < a + k + p := h2
        simp only [Perm.mul_apply]
        rw [segHom_apply_not _ _ _ τ h1]
        have hs := segHom_apply_seg (n := n) (a + k) p (by omega) ρ ⟨x.val - (a + k), by omega⟩
        have hx1 : (⟨a + k + (x.val - (a + k)), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
        rw [hx1] at hs; rw [hs, segHom_apply_not _ _ _ τ (by simp [InSeg])]
      · simp only [Perm.mul_apply, segHom_apply_not _ _ _ τ h1, segHom_apply_not _ _ _ ρ h2]
  have hSQ_comm : SQ (n := n) (μ := μ) a k (by omega) * SQ (n := n) (μ := μ) (a + k) p (by omega) =
      SQ (n := n) (μ := μ) (a + k) p (by omega) * SQ (n := n) (μ := μ) a k (by omega) := by
    simp only [SQ, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [hcomm_LR, smul_smul, smul_smul, mul_comm]
  have hSQ_mul_rep : ∀ (q L : ℕ) (hqL : q + L ≤ n) (τ : Perm (Fin L)),
      SQ (n := n) (μ := μ) q L hqL * rep n μ (segHom q L hqL τ) = ((Perm.sign τ : ℤ) : ℚ) • SQ q L hqL := by
    intro q L hqL τ
    simp only [SQ, Finset.sum_mul, smul_mul_assoc, ← map_mul]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, smul_smul, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have h1 := sign_mul_self_rat τ
    congr 1; field_simp; linear_combination (-1 : ℚ) * h1
  -- Expand `SQ a (k + p)` and evaluate each `σ` via `perm_doubleCoset_decomp`
  let SL := SQ (n := n) (μ := μ) a k (by omega)
  let SR := SQ (n := n) (μ := μ) (a + k) p (by omega)
  have hterm : ∀ σ : Perm (Fin (k + p)),
      (((Perm.sign σ : ℤ) : ℚ) / ((k + p).factorial : ℚ)) •
        (SL * SR * rep n μ (segHom a (k + p) h σ) * SL * SR) =
      ((-1 : ℚ) ^ crossNum k p σ / ((k + p).factorial : ℚ)) •
        (SL * SR * rep n μ (Cone.blockSwap (a + k - crossNum k p σ) (crossNum k p σ)) * SL * SR) := by
    intro σ
    set j := crossNum k p σ
    have hjk : j ≤ k := crossNum_le_left k p σ
    obtain ⟨τ₁, τ₂, ρ₁, ρ₂, hdec⟩ := perm_doubleCoset_decomp h hkp σ
    have hsgn_seg : ∀ (q L : ℕ) (hqL : q + L ≤ n) (π : Perm (Fin L)),
        Perm.sign (segHom q L hqL π) = Perm.sign π := fun q L hqL π => by
      simp [segHom]
    have hsgn : ((Perm.sign σ : ℤ) : ℚ) =
        ((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ) * (-1 : ℚ) ^ j *
          ((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ) := by
      have h1 := congrArg (fun g : Perm (Fin n) => ((Perm.sign g : ℤ) : ℚ)) hdec
      simp only [hsgn_seg, map_mul, Units.val_mul, Int.cast_mul] at h1
      change ((Perm.sign σ : ℤ) : ℚ) =
        ((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ) *
          ((Perm.sign (Cone.blockSwap (a + k - j) j : Perm (Fin n)) : ℤ) : ℚ) *
          ((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ) at h1
      rw [sign_blockSwap (n := n) (a + k - j) j (by omega)] at h1
      exact h1
    rw [hdec, map_mul, map_mul, map_mul, map_mul]
    have hleft : SL * SR * (rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁)) =
        (((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ)) • (SL * SR) := by
      have hcomm' : SL * SR = SR * SL := hSQ_comm
      calc SL * SR * (rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁))
          = (SR * SL) * rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁) := by
            rw [hcomm']; simp only [Matrix.mul_assoc]
        _ = SR * (SL * rep n μ (segHom a k (by omega) τ₁)) * rep n μ (segHom (a + k) p (by omega) ρ₁) := by
            simp only [Matrix.mul_assoc]
        _ = ((Perm.sign τ₁ : ℤ) : ℚ) • ((SL * SR) * rep n μ (segHom (a + k) p (by omega) ρ₁)) := by
            rw [hSQ_mul_rep, Matrix.mul_smul, Matrix.smul_mul, ← hcomm']
        _ = ((Perm.sign τ₁ : ℤ) : ℚ) • (SL * (SR * rep n μ (segHom (a + k) p (by omega) ρ₁))) := by
            simp only [Matrix.mul_assoc]
        _ = (((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ)) • (SL * SR) := by
            rw [hSQ_mul_rep, Matrix.mul_smul, smul_smul]
    have hright : (rep n μ (segHom a k (by omega) τ₂) * rep n μ (segHom (a + k) p (by omega) ρ₂)) * SL * SR =
        (((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ)) • (SL * SR) := by
      have hL : rep n μ (segHom a k (by omega) τ₂) * SL = ((Perm.sign τ₂ : ℤ) : ℚ) • SL :=
        rep_segHom_mul_SQ a k (by omega) τ₂
      have hR : rep n μ (segHom (a + k) p (by omega) ρ₂) * SR = ((Perm.sign ρ₂ : ℤ) : ℚ) • SR :=
        rep_segHom_mul_SQ (a + k) p (by omega) ρ₂
      have hc : rep n μ (segHom (a + k) p (by omega) ρ₂) * SL = SL * rep n μ (segHom (a + k) p (by omega) ρ₂) := by
        refine SQ_comm (n := n) (p := a) (L := k) (by omega) _ fun i hi => ?_
        have hsub : rep n μ (segHom (a + k) p (by omega) ρ₂) * M (a + i) (by omega) =
            M (a + i) (by omega) * rep n μ (segHom (a + k) p (by omega) ρ₂) := by
          symm
          exact rep_segHom_comm (n := n) (p := a + k) (L := p) (by omega) _
            (fun l hl => M_comm_far (by omega) (by omega) (Or.inl (by omega))) ρ₂
        exact hsub
      calc (rep n μ (segHom a k (by omega) τ₂) * rep n μ (segHom (a + k) p (by omega) ρ₂)) * SL * SR
          = rep n μ (segHom a k (by omega) τ₂) * (rep n μ (segHom (a + k) p (by omega) ρ₂) * SL) * SR := by
            simp only [Matrix.mul_assoc]
        _ = (rep n μ (segHom a k (by omega) τ₂) * SL) * (rep n μ (segHom (a + k) p (by omega) ρ₂) * SR) := by
            rw [hc]; simp only [Matrix.mul_assoc]
        _ = (((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ)) • (SL * SR) := by
            rw [hL, hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hbig : SL * SR * (rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁) *
          rep n μ (Cone.blockSwap (a + k - j) j) *
          rep n μ (segHom a k (by omega) τ₂) * rep n μ (segHom (a + k) p (by omega) ρ₂)) * SL * SR =
        ((((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ)) *
          (((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ))) •
        (SL * SR * rep n μ (Cone.blockSwap (a + k - j) j) * SL * SR) := by
      calc SL * SR * (rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁) *
            rep n μ (Cone.blockSwap (a + k - j) j) *
            rep n μ (segHom a k (by omega) τ₂) * rep n μ (segHom (a + k) p (by omega) ρ₂)) * SL * SR
          = (SL * SR * (rep n μ (segHom a k (by omega) τ₁) * rep n μ (segHom (a + k) p (by omega) ρ₁))) *
              rep n μ (Cone.blockSwap (a + k - j) j) *
              ((rep n μ (segHom a k (by omega) τ₂) * rep n μ (segHom (a + k) p (by omega) ρ₂)) * SL * SR) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [hleft, hright, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              simp only [Matrix.mul_assoc]
    rw [hbig, smul_smul, hsgn]
    congr 1
    have s1 := sign_mul_self_rat τ₁
    have s2 := sign_mul_self_rat ρ₁
    have s3 := sign_mul_self_rat τ₂
    have s4 := sign_mul_self_rat ρ₂
    have hfac : (((k + p).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hmul : ((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ) * (-1 : ℚ) ^ j *
          ((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ) *
          (((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ) *
            (((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ))) = (-1 : ℚ) ^ j := by
      calc _ = (((Perm.sign τ₁ : ℤ) : ℚ) * ((Perm.sign τ₁ : ℤ) : ℚ)) *
              (((Perm.sign ρ₁ : ℤ) : ℚ) * ((Perm.sign ρ₁ : ℤ) : ℚ)) *
              (((Perm.sign τ₂ : ℤ) : ℚ) * ((Perm.sign τ₂ : ℤ) : ℚ)) *
              (((Perm.sign ρ₂ : ℤ) : ℚ) * ((Perm.sign ρ₂ : ℤ) : ℚ)) * (-1 : ℚ) ^ j := by ring
        _ = (-1 : ℚ) ^ j := by rw [s1, s2, s3, s4]; ring
    rw [div_mul_eq_mul_div, hmul]
  change (((k + p).choose k : ℚ)) • (SL * SR * SQ a (k + p) h * SL * SR) = _
  rw [SQ, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hterm]
  rw [Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (g := crossNum k p) (t := Finset.range (k + 1))
    (fun σ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (crossNum_le_left k p σ)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (k + p)) => crossNum k p σ = j),
      (((k + p).choose k : ℚ)) •
        (((-1 : ℚ) ^ crossNum k p σ / ((k + p).factorial : ℚ)) •
          (SL * SR * rep n μ (Cone.blockSwap (a + k - crossNum k p σ) (crossNum k p σ)) * SL * SR)) =
      (((k + p).choose k : ℚ) * ((-1 : ℚ) ^ j / ((k + p).factorial : ℚ))) •
        (SL * SR * rep n μ (Cone.blockSwap (a + k - j) j) * SL * SR) := by
    intro σ hσ
    rw [(Finset.mem_filter.1 hσ).2, smul_smul]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    card_crossNum k p j hjk (hjk.trans hkp)]
  congr 1
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k p)
  rw [Nat.add_sub_cancel_left] at hch
  have hchQ : ((k + p).choose k : ℚ) * (k.factorial : ℚ) * (p.factorial : ℚ) = ((k + p).factorial : ℚ) := by
    exact_mod_cast hch
  have hfac : ((k + p).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hfac]
  rw [← hchQ]
  ring

/-- Right absorption: `SQ m p * rep (blockSwap (m - j) j) * SQ (m - j) j = SQ m p * rep (blockSwap (m - j) j)`
for `j ≤ p` and `j ≤ m`. -/
private theorem SQ_mul_blockSwap_mul_SQ {n m p j : ℕ} {μ : YoungDiagram}
    (hmp : m + p ≤ n) (hjm : j ≤ m) (hjp : j ≤ p) :
    SQ (μ := μ) m p hmp * rep n μ (Cone.blockSwap (m - j) j) * SQ (m - j) j (by omega) =
      SQ m p hmp * rep n μ (Cone.blockSwap (m - j) j) := by
  have hconj : ∀ τ : Perm (Fin j),
      (Cone.blockSwap (m - j) j : Perm (Fin n)) * segHom (m - j) j (by omega) τ =
        segHom m p hmp (embedPerm hjp τ) * Cone.blockSwap (m - j) j := by
    intro τ; ext x
    simp only [Perm.mul_apply]
    by_cases h1 : InSeg (m - j) j x
    · have h1' : m - j ≤ x.val ∧ x.val < m - j + j := h1
      have hx1 : x = ⟨m - j + (x.val - (m - j)), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hs := segHom_apply_seg (n := n) (m - j) j (by omega) τ ⟨x.val - (m - j), by omega⟩
      rw [← hx1] at hs
      rw [hs, blockSwap_old (a := m - j) (t := j) (by omega) _ (τ _).2]
      have h2 := blockSwap_old (n := n) (a := m - j) (t := j) (by omega) (x.val - (m - j)) (by omega)
      rw [← hx1] at h2; rw [h2]
      have h3 := segHom_apply_seg (n := n) m p hmp (embedPerm hjp τ) ⟨x.val - (m - j), by omega⟩
      have h4 : (⟨m - j + j + (x.val - (m - j)), by omega⟩ : Fin n) =
          ⟨m + (x.val - (m - j)), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h4, h3]
      have hcast : (⟨x.val - (m - j), by omega⟩ : Fin p) = Fin.castLE hjp ⟨x.val - (m - j), by omega⟩ :=
        Fin.ext rfl
      have h5 : embedPerm hjp τ ⟨x.val - (m - j), by omega⟩ =
          Fin.castLE hjp (τ ⟨x.val - (m - j), by omega⟩) := by
        rw [hcast]; exact embedPerm_apply_castLE hjp τ _
      dsimp only; rw [h5]; simp; omega
    · by_cases h2 : InSeg m j x
      · have h2' : m ≤ x.val ∧ x.val < m + j := h2
        have hx2 : x = ⟨m - j + j + (x.val - m), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [segHom_apply_not (m - j) j (by omega) τ h1]
        have hb := blockSwap_new (n := n) (a := m - j) (t := j) (by omega) (x.val - m) (by omega)
        rw [← hx2] at hb; rw [hb]
        rw [segHom_apply_not m p hmp _ (by simp [InSeg]; omega)]
      · rw [segHom_apply_not (m - j) j (by omega) τ h1,
          blockSwap_out x (by simp [InSeg] at h1 h2; omega)]
        by_cases h3 : InSeg m p x
        · have h3' : m ≤ x.val ∧ x.val < m + p := h3
          have h2' : ¬(m ≤ x.val ∧ x.val < m + j) := h2
          have hx3 : x = ⟨m + (x.val - m), by omega⟩ := Fin.ext (by dsimp only; omega)
          have h4 := segHom_apply_seg (n := n) m p hmp (embedPerm hjp τ) ⟨x.val - m, by omega⟩
          rw [← hx3] at h4; rw [h4]
          dsimp only
          rw [embedPerm_apply_of_le hjp τ (by simp; omega)]
          dsimp only; omega
        · rw [segHom_apply_not m p hmp _ h3]
  have hsgn_emb : ∀ τ : Perm (Fin j), Perm.sign (embedPerm hjp τ) = Perm.sign τ := by
    intro τ
    have hcomp : embedPerm hjp = segHom 0 j (by omega : 0 + j ≤ p) := by
      ext σ x
      by_cases hx : x.val < j
      · have h1 := embedPerm_apply_castLE hjp σ ⟨x.val, hx⟩
        have h2 := segHom_apply_seg (n := p) 0 j (by omega : 0 + j ≤ p) σ ⟨x.val, hx⟩
        have e1 : Fin.castLE hjp ⟨x.val, hx⟩ = x := Fin.ext rfl
        have e2 : (⟨0 + x.val, by omega⟩ : Fin p) = x := Fin.ext (by simp)
        rw [e1] at h1; rw [e2] at h2; rw [h1, h2]; simp
      · rw [embedPerm_apply_of_le hjp σ (by omega),
          segHom_apply_not 0 j (by omega : 0 + j ≤ p) σ (by simp [InSeg]; omega)]
    rw [hcomp]; simp [segHom]
  have hSQ_mul_rep : ∀ ρ : Perm (Fin p),
      SQ (μ := μ) m p hmp * rep n μ (segHom m p hmp ρ) = ((Perm.sign ρ : ℤ) : ℚ) • SQ m p hmp := by
    intro ρ
    simp only [SQ, Finset.sum_mul, smul_mul_assoc, ← map_mul]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, smul_smul, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have h1 := sign_mul_self_rat ρ
    congr 1; field_simp; linear_combination (-1 : ℚ) * h1
  conv_lhs =>
    rw [show SQ (μ := μ) (m - j) j (by omega) =
      ∑ τ : Perm (Fin j), (((Perm.sign τ : ℤ) : ℚ) / (j.factorial : ℚ)) •
        rep n μ (segHom (m - j) j (by omega) τ) from rfl]
  rw [Matrix.mul_sum]
  have hterm : ∀ τ : Perm (Fin j),
      SQ (μ := μ) m p hmp * rep n μ (Cone.blockSwap (m - j) j) *
        ((((Perm.sign τ : ℤ) : ℚ) / (j.factorial : ℚ)) • rep n μ (segHom (m - j) j (by omega) τ)) =
      ((j.factorial : ℚ)⁻¹) • (SQ m p hmp * rep n μ (Cone.blockSwap (m - j) j)) := by
    intro τ
    rw [Matrix.mul_smul, Matrix.mul_assoc, ← map_mul, hconj τ, map_mul, ← Matrix.mul_assoc,
      hSQ_mul_rep, hsgn_emb, Matrix.smul_mul, smul_smul]
    congr 1
    have h1 := sign_mul_self_rat τ
    have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    field_simp [hfac]; linear_combination h1
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)), one_smul]

/-- Independence of the column trace from the choice of prefix tableau `R : SYT r δ`. -/
private theorem trace_col_indep_prefix {n r p j : ℕ} {μ : YoungDiagram} {δ : Nat.Partition r}
    (hmp : (r + j) + p ≤ n) (β' : Nat.Partition (r + j))
    (R₁ R₂ : SYT r (YoungDiagram.ofPartition δ)) :
    Matrix.trace (Pj (μ := μ) (dRQ R₁) β' * SQ (r + j) p hmp * rep n μ (Cone.blockSwap r j)) =
      Matrix.trace (Pj (μ := μ) (dRQ R₂) β' * SQ (r + j) p hmp * rep n μ (Cone.blockSwap r j)) := by
  -- Build the involution `φ : SYT n μ ≃ SYT n μ` replacing prefix `R₁` with `R₂` (and vice versa)
  have hmem_δ : ∀ (R : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ), PA R c r →
      ∀ (i : Fin r), (R.1 i).1 ∈ μ.cells := fun R c hP i => by
    have := hP ⟨i.val, by omega⟩ i rfl i.2
    change cellOf R.1 i ∈ μ.cells
    rw [← this]; exact (YoungDiagram.mem_cells _).2 (cellOf_mem c.1 _)
  have hsh_of_PA : ∀ (R : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ), PA R c r → Sh c r δ := by
    intro R c hP i
    constructor
    · intro hi
      rw [hP i ⟨i.val, hi⟩ rfl hi]; exact (R.1 ⟨i.val, hi⟩).2
    · intro hmem
      let j0 := R.1.symm ⟨cellOf c.1 i, hmem⟩
      have h1 := hP ⟨j0.val, by omega⟩ j0 rfl j0.2
      have h2 : cellOf R.1 j0 = cellOf c.1 i := congrArg Subtype.val (Equiv.apply_symm_apply R.1 _)
      have h3 := cellOf_injective c.1 (h1.trans h2)
      rw [← h3]; exact j0.2
  -- Build a helper that swaps prefix `Ra` to `Rb` on a tableau satisfying `PA Ra c r`
  let repl (Ra Rb : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ) (hP : PA Ra c r) : SYT n μ :=
    let fn : Fin n → μ.cells := fun i =>
      if hi : i.val < r then
        ⟨(Rb.1 ⟨i.val, hi⟩).1, by
          have hm : (Rb.1 ⟨i.val, hi⟩).1 ∈ (YoungDiagram.ofPartition δ).cells := (Rb.1 _).2
          let j0 := Ra.1.symm ⟨(Rb.1 ⟨i.val, hi⟩).1, hm⟩
          have h1 := hP ⟨j0.val, by omega⟩ j0 rfl j0.2
          have h2 : (Ra.1 j0).1 = (Rb.1 ⟨i.val, hi⟩).1 := congrArg Subtype.val (Equiv.apply_symm_apply Ra.1 _)
          rw [← h2]; change cellOf Ra.1 j0 ∈ μ.cells; rw [← h1]; exact (c.1 ⟨j0.val, by omega⟩).2⟩
      else c.1 i
    have hbij : Function.Bijective fn := by
      refine (Fintype.bijective_iff_injective_and_card fn).2 ⟨?_, by rw [Fintype.card_fin, ← Fintype.card_congr c.1, Fintype.card_fin]⟩
      intro i₁ i₂ h12
      by_cases hi1 : i₁.val < r <;> by_cases hi2 : i₂.val < r
      · simp only [fn, hi1, hi2, dite_true, Subtype.mk.injEq] at h12
        exact Fin.ext (Fin.mk.inj (Rb.1.injective (Subtype.ext h12)))
      · simp only [fn, hi1, hi2, dite_true, dite_false] at h12
        have hmem : cellOf c.1 i₂ ∈ (YoungDiagram.ofPartition δ).cells := by
          change (c.1 i₂).1 ∈ _; rw [← h12]; exact (Rb.1 _).2
        have := (hsh_of_PA Ra c hP i₂).2 hmem; omega
      · simp only [fn, hi1, hi2, dite_true, dite_false] at h12
        have hmem : cellOf c.1 i₁ ∈ (YoungDiagram.ofPartition δ).cells := by
          change (c.1 i₁).1 ∈ _; rw [h12]; exact (Rb.1 _).2
        have := (hsh_of_PA Ra c hP i₁).2 hmem; omega
      · simp only [fn, hi1, hi2, dite_false] at h12
        exact c.1.injective h12
    ⟨Equiv.ofBijective fn hbij, fun i₁ i₂ hle => by
      change (fn i₁).1 ≤ (fn i₂).1 at hle
      by_cases hi1 : i₁.val < r <;> by_cases hi2 : i₂.val < r
      · simp only [fn, hi1, hi2, dite_true] at hle
        exact Fin.le_def.2 (Fin.le_def.1 (Rb.2 ⟨i₁.val, hi1⟩ ⟨i₂.val, hi2⟩ hle))
      · exact Fin.le_def.2 (by omega)
      · simp only [fn, hi1, hi2, dite_true, dite_false] at hle
        exfalso
        have hmem : cellOf c.1 i₁ ∈ (YoungDiagram.ofPartition δ).cells :=
          (YoungDiagram.mem_cells _).2 ((YoungDiagram.ofPartition δ).isLowerSet hle
            ((YoungDiagram.mem_cells _).1 (Rb.1 _).2))
        have := (hsh_of_PA Ra c hP i₁).2 hmem; omega
      · simp only [fn, hi1, hi2, dite_false] at hle
        exact c.2 i₁ i₂ hle⟩
  have hrepl_PA : ∀ (Ra Rb : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ) (hP : PA Ra c r),
      PA Rb (repl Ra Rb c hP) r := by
    intro Ra Rb c hP i l hil hl
    change ((repl Ra Rb c hP).1 i).1 = (Rb.1 l).1
    simp only [repl, Equiv.ofBijective_apply, hil ▸ hl, dite_true]
    congr 2; exact Fin.ext hil
  have hrepl_ge : ∀ (Ra Rb : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ) (hP : PA Ra c r)
      (i : Fin n), r ≤ i.val → (repl Ra Rb c hP).1 i = c.1 i := by
    intro Ra Rb c hP i hi
    simp [repl, show ¬(i.val < r) by omega]
  have hrepl_invol : ∀ (Ra Rb : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ) (hP : PA Ra c r),
      repl Rb Ra (repl Ra Rb c hP) (hrepl_PA Ra Rb c hP) = c := by
    intro Ra Rb c hP
    apply Subtype.ext; apply Equiv.ext; intro i
    by_cases hi : i.val < r
    · apply Subtype.ext
      change ((repl Rb Ra (repl Ra Rb c hP) (hrepl_PA Ra Rb c hP)).1 i).1 = cellOf c.1 i
      simp only [repl, Equiv.ofBijective_apply, hi, dite_true]
      exact (hP i ⟨i.val, hi⟩ rfl hi).symm
    · rw [hrepl_ge Rb Ra (repl Ra Rb c hP) (hrepl_PA Ra Rb c hP) i (not_lt.1 hi),
        hrepl_ge Ra Rb c hP i (not_lt.1 hi)]
  have hrepl_Sh : ∀ (Ra Rb : SYT r (YoungDiagram.ofPartition δ)) (c : SYT n μ) (hP : PA Ra c r),
      Sh (repl Ra Rb c hP) (r + j) β' ↔ Sh c (r + j) β' := by
    intro Ra Rb c hP
    have hδβ : (YoungDiagram.ofPartition δ).cells ⊆ (YoungDiagram.ofPartition β').cells ↔
        ∀ i : Fin n, i.val < r → cellOf c.1 i ∈ (YoungDiagram.ofPartition β').cells := by
      constructor
      · intro hsub i hi; exact hsub ((hsh_of_PA Ra c hP i).1 hi)
      · intro hall x hx
        let l := Ra.1.symm ⟨x, hx⟩
        have h1 := hP ⟨l.val, by omega⟩ l rfl l.2
        have h2 : cellOf Ra.1 l = x := congrArg Subtype.val (Equiv.apply_symm_apply Ra.1 _)
        rw [← h2, ← h1]; exact hall ⟨l.val, by omega⟩ l.2
    constructor <;> intro hS i
    · by_cases hi : i.val < r
      · have hmem : cellOf (repl Ra Rb c hP).1 i ∈ (YoungDiagram.ofPartition β').cells :=
          (hS i).1 (by omega)
        have hδsub : (YoungDiagram.ofPartition δ).cells ⊆ (YoungDiagram.ofPartition β').cells := by
          intro x hx
          let l := Rb.1.symm ⟨x, hx⟩
          have h1 := (hrepl_PA Ra Rb c hP) ⟨l.val, by omega⟩ l rfl l.2
          have h2 : cellOf Rb.1 l = x := congrArg Subtype.val (Equiv.apply_symm_apply Rb.1 _)
          rw [← h2, ← h1]; exact (hS ⟨l.val, by omega⟩).1 (by simp; omega)
        exact iff_of_true (by omega) (hδsub ((hsh_of_PA Ra c hP i).1 hi))
      · have heq := congrArg Subtype.val (hrepl_ge Ra Rb c hP i (not_lt.1 hi))
        simpa [cellOf, heq] using hS i
    · by_cases hi : i.val < r
      · have hδsub : (YoungDiagram.ofPartition δ).cells ⊆ (YoungDiagram.ofPartition β').cells :=
          hδβ.2 fun l hl => (hS l).1 (by omega)
        have hmem : cellOf (repl Ra Rb c hP).1 i ∈ (YoungDiagram.ofPartition δ).cells := by
          rw [hrepl_PA Ra Rb c hP i ⟨i.val, hi⟩ rfl hi]; exact (Rb.1 _).2
        exact iff_of_true (by omega) (hδsub hmem)
      · have heq := congrArg Subtype.val (hrepl_ge Ra Rb c hP i (not_lt.1 hi))
        simpa [cellOf, heq] using hS i
  -- Build the global bijection `φ` (when `R₁ = R₂` the result is trivial; otherwise swap `PA R₁` and `PA R₂`)
  by_cases hR12 : R₁ = R₂
  · rw [hR12]
  have hdisj : ∀ c : SYT n μ, ¬ (PA R₁ c r ∧ PA R₂ c r) := by
    rintro c ⟨h1, h2⟩
    apply hR12
    apply Subtype.ext; apply Equiv.ext; intro l; apply Subtype.ext
    exact (h1 ⟨l.val, by omega⟩ l rfl l.2).symm.trans (h2 ⟨l.val, by omega⟩ l rfl l.2)
  let φfun : SYT n μ → SYT n μ := fun c =>
    if h1 : PA R₁ c r then repl R₁ R₂ c h1
    else if h2 : PA R₂ c r then repl R₂ R₁ c h2
    else c
  have hφ_invol : ∀ c : SYT n μ, φfun (φfun c) = c := by
    intro c
    by_cases h1 : PA R₁ c r
    · have hp2 : PA R₂ (repl R₁ R₂ c h1) r := hrepl_PA R₁ R₂ c h1
      have hnp1 : ¬ PA R₁ (repl R₁ R₂ c h1) r := fun h' => hdisj _ ⟨h', hp2⟩
      simp only [φfun, h1, dite_true, hnp1, dite_false, hp2, hrepl_invol]
    · by_cases h2 : PA R₂ c r
      · have hp1 : PA R₁ (repl R₂ R₁ c h2) r := hrepl_PA R₂ R₁ c h2
        simp only [φfun, h1, h2, dite_false, dite_true, hp1, hrepl_invol]
      · simp [φfun, h1, h2]
  let φ : SYT n μ ≃ SYT n μ := ⟨φfun, φfun, hφ_invol, hφ_invol⟩
  have hφ_ge : ∀ (c : SYT n μ) (i : Fin n), r ≤ i.val → (φ c).1 i = c.1 i := by
    intro c i hi
    simp only [φ, Equiv.coe_fn_mk, φfun]
    split_ifs with h1 h2
    · exact hrepl_ge R₁ R₂ c h1 i hi
    · exact hrepl_ge R₂ R₁ c h2 i hi
    · rfl
  have hφ_sw : ∀ (k : ℕ) (hk : k + 1 < n), r ≤ k → ∀ c c' : SYT n μ,
      (φ c').1 = sw k hk (φ c).1 ↔ c'.1 = sw k hk c.1 := by
    intro k hk hrk c c'
    have hPA_sw : ∀ (R : SYT r (YoungDiagram.ofPartition δ)) (a b : SYT n μ),
        b.1 = sw k hk a.1 → (PA R b r ↔ PA R a r) := by
      intro R a b hab
      have hpref := prefInv_dRQ (n := n) (μ := μ) R k hk a b hrk hab
      simp only [dRQ] at hpref
      by_cases h : PA R a r <;> by_cases h' : PA R b r <;> simp [h, h'] at hpref ⊢
    have hsw_fwd : ∀ a b : SYT n μ, b.1 = sw k hk a.1 → (φ b).1 = sw k hk (φ a).1 := by
      intro a b hab
      apply Equiv.ext; intro i
      by_cases hi : i.val < r
      · have hsw_i : (sw k hk (φ a).1) i = (φ a).1 i := by
          simp only [sw, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (by intro h'; rw [h'] at hi; simp at hi; omega)
            (by intro h'; rw [h'] at hi; simp at hi; omega)]
        rw [hsw_i]
        have h1iff := hPA_sw R₁ a b hab
        have h2iff := hPA_sw R₂ a b hab
        simp only [φ, Equiv.coe_fn_mk, φfun]
        by_cases h1 : PA R₁ a r
        · simp only [h1, h1iff.2 h1, dite_true]
          apply Subtype.ext
          change ((repl R₁ R₂ b (h1iff.2 h1)).1 i).1 = ((repl R₁ R₂ a h1).1 i).1
          simp [repl, hi]
        · by_cases h2 : PA R₂ a r
          · simp only [h1, h1iff.not.2 h1, h2, h2iff.2 h2, dite_false, dite_true]
            apply Subtype.ext; simp [repl, hi]
          · simp only [h1, h1iff.not.2 h1, h2, h2iff.not.2 h2, dite_false]
            rw [hab]; simp only [sw, Equiv.trans_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (by intro h'; rw [h'] at hi; simp at hi; omega)
              (by intro h'; rw [h'] at hi; simp at hi; omega)]
      · rw [hφ_ge b i (not_lt.1 hi), hab]
        simp only [sw, Equiv.trans_apply]
        have hge : r ≤ (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i).val := by
          simp only [Equiv.swap_apply_def]; split_ifs <;> first | omega | (simp; omega)
        rw [hφ_ge a _ hge]
    exact ⟨fun h => by have := hsw_fwd (φ c) (φ c') h; simpa [φ, hφ_invol] using this,
           hsw_fwd c c'⟩
  have hφ_M : ∀ (k : ℕ) (hk : k + 1 < n), r ≤ k → ∀ c c' : SYT n μ,
      M (μ := μ) k hk (φ c) (φ c') = M (μ := μ) k hk c c' := by
    intro k hk hrk c c'
    have hD : Seminormal.D k hk (φ c).1 = Seminormal.D k hk c.1 := by
      simp only [Seminormal.D, cellOf]
      rw [hφ_ge c ⟨k + 1, hk⟩ (by simp; omega), hφ_ge c ⟨k, by omega⟩ (by simp; omega)]
    simp only [M, φ.injective.eq_iff, hφ_sw k hk hrk, hD]
  have hφ_rep_seg : ∀ (σ : Perm (Fin (n - r))) (c c' : SYT n μ),
      rep n μ (segHom r (n - r) (by omega) σ) (φ c) (φ c') =
        rep n μ (segHom r (n - r) (by omega) σ) c c' := by
    intro σ
    refine perm_induction (fun σ => ∀ c c',
        rep n μ (segHom r (n - r) (by omega) σ) (φ c) (φ c') =
          rep n μ (segHom r (n - r) (by omega) σ) c c')
      (fun c c' => by simp [Matrix.one_apply, φ.injective.eq_iff])
      (fun σ₁ σ₂ h₁ h₂ c c' => by
        rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
        refine (Fintype.sum_equiv φ _ _ fun d => ?_).symm
        rw [h₁, h₂])
      (fun i hi c c' => by
        rw [segHom_swap, rep_swap]
        exact hφ_M (r + i) (by omega) (by omega) c c') σ
  -- Both `segHom (r + j) p hmp τ` and `blockSwap r j` lie in the image of `segHom r (n - r)`
  have hφ_in_seg : ∀ (g : Perm (Fin n)), (∀ x : Fin n, x.val < r → g x = x) →
      ∀ c c' : SYT n μ, rep n μ g (φ c) (φ c') = rep n μ g c c' := by
    intro g hg c c'
    have hge : ∀ x : Fin n, r ≤ x.val → r ≤ (g x).val := by
      intro x hx; by_contra hlt
      have := hg (g x) (not_le.1 hlt)
      have := g.injective this
      rw [← this] at hlt; omega
    let σfun : Fin (n - r) → Fin (n - r) := fun i =>
      ⟨(g ⟨r + i.val, by have := i.2; omega⟩).val - r,
        by
          have hlt := (g ⟨r + i.val, by have := i.2; omega⟩).2
          have hlo := hge ⟨r + i.val, by have := i.2; omega⟩ (by simp)
          omega⟩
    have hσbij : Function.Bijective σfun := by
      refine (Fintype.bijective_iff_injective_and_card σfun).2 ⟨fun i₁ i₂ h12 => ?_, rfl⟩
      have h1 := hge ⟨r + i₁.val, by have := i₁.2; omega⟩ (by simp)
      have h2 := hge ⟨r + i₂.val, by have := i₂.2; omega⟩ (by simp)
      have hval := Fin.mk.inj h12
      have heq : g ⟨r + i₁.val, by have := i₁.2; omega⟩ = g ⟨r + i₂.val, by have := i₂.2; omega⟩ := Fin.ext (by omega)
      have := Fin.mk.inj (g.injective heq)
      exact Fin.ext (by omega)
    let σ : Perm (Fin (n - r)) := Equiv.ofBijective σfun hσbij
    have hg_eq : g = segHom r (n - r) (by omega) σ := by
      ext x
      by_cases hx : x.val < r
      · rw [hg x hx, segHom_apply_not r (n - r) (by omega) σ (by simp [InSeg]; omega)]
      · have hx2 := x.2
        have hs := segHom_apply_seg (n := n) r (n - r) (by omega) σ ⟨x.val - r, by omega⟩
        have hx1 : (⟨r + (x.val - r), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
        rw [hx1] at hs; rw [hs]
        change (g x).val = r + ((g ⟨r + (x.val - r), by omega⟩).val - r)
        rw [hx1]; have := hge x (not_lt.1 hx); omega
    rw [hg_eq]
    exact hφ_rep_seg σ c c'
  set X : Matrix (SYT n μ) (SYT n μ) ℚ :=
    SQ (μ := μ) (r + j) p hmp * rep n μ (Cone.blockSwap r j)
  have hφ_X : ∀ c c' : SYT n μ, X (φ c) (φ c') = X c c' := by
    intro c c'
    simp only [X, Matrix.mul_apply]
    refine (Fintype.sum_equiv φ _ _ fun d => ?_).symm
    congr 1
    · simp only [SQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
      exact (hφ_in_seg (segHom (r + j) p hmp τ) (fun x hx =>
        segHom_apply_not (r + j) p hmp τ (by simp [InSeg]; omega)) c d).symm
    · exact (hφ_in_seg (Cone.blockSwap r j) (fun x hx => blockSwap_out x (Or.inl hx)) d c').symm
  -- Finally, match diagonals via `φ`
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change Matrix.trace (Pj (μ := μ) (dRQ R₁) β' * X) = Matrix.trace (Pj (μ := μ) (dRQ R₂) β' * X)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Fintype.sum_equiv φ _ _ fun c => ?_
  rw [Finset.sum_eq_single c, Finset.sum_eq_single (φ c)]
  · rw [hφ_X c c]
    congr 1
    simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dRQ]
    by_cases h1 : PA R₁ c r
    · have hp2 : PA R₂ (φ c) r := by simp only [φ, Equiv.coe_fn_mk, φfun, h1, dite_true]; exact hrepl_PA R₁ R₂ c h1
      have hsh : Sh (φ c) (r + j) β' ↔ Sh c (r + j) β' := by
        simp only [φ, Equiv.coe_fn_mk, φfun, h1, dite_true]; exact hrepl_Sh R₁ R₂ c h1
      simp [h1, hp2, hsh]
    · have hnp2 : ¬ PA R₂ (φ c) r := by
        simp only [φ, Equiv.coe_fn_mk, φfun, h1, dite_false]
        split_ifs with h2
        · exact fun hp2 => hdisj _ ⟨hrepl_PA R₂ R₁ c h2, hp2⟩
        · exact h2
      simp [h1, hnp2]
  · intro d _ hd; simp [Pj, PrQ, Matrix.diagonal_apply_ne _ hd.symm]
  · simp
  · intro d _ hd; simp [Pj, PrQ, Matrix.diagonal_apply_ne _ hd.symm]
  · simp

/-- If `K ⊆ J` is not a legal horizontal removal of `β` (while `J` is), then `sliceWeight K J = 0`. -/
private theorem sliceWeight_eq_zero_of_not_horizRemoval {β : YoungDiagram} {J K : Finset (ℕ × ℕ)}
    (hJ : IsHorizRemoval β J) (hKJ : K ⊆ J) (hnot : ¬ IsHorizRemoval β K) :
    sliceWeight K J = 0 := by
  have hsub : K ⊆ β.cells := hKJ.trans hJ.1
  have hdown : ∀ c ∈ K, (c.1 + 1, c.2) ∉ β.cells := fun c hc => hJ.2.1 c (hKJ hc)
  have hnot_right : ¬ (∀ c ∈ K, (c.1, c.2 + 1) ∈ β.cells → (c.1, c.2 + 1) ∈ K) :=
    fun hr => hnot ⟨hsub, hdown, hr⟩
  push Not at hnot_right
  obtain ⟨c, hcK, hc_mem, hc_notK⟩ := hnot_right
  have hc_inJ : (c.1, c.2 + 1) ∈ J := hJ.2.2 c (hKJ hcK) hc_mem
  have hc_sdiff : (c.1, c.2 + 1) ∈ J \ K := Finset.mem_sdiff.2 ⟨hc_inJ, hc_notK⟩
  unfold sliceWeight
  refine Finset.prod_eq_zero hc_sdiff (Finset.prod_eq_zero hcK ?_)
  simp only [cellCont]; push_cast
  have hdiff : ((c.2 : ℚ) - c.1) - ((c.2 : ℚ) + 1 - c.1) = -1 := by ring
  rw [hdiff]; norm_num

/-- Extend a standard tableau `R : SYT k δ` to `SYT n μ` whenever `δ ⊆ μ`. -/
private noncomputable def extendSYT {k n : ℕ} {δ μ : YoungDiagram} (hk : k ≤ n)
    (hδ : δ.card = k) (hμ : μ.card = n) (hsub : δ.cells ⊆ μ.cells) (R : SYT k δ) :
    {c : SYT n μ // PA R c k} := by
  classical
  have hsdiff_card : (μ.cells \ δ.cells).card = n - k := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [YoungDiagram.card] at hδ hμ; omega
  let eRem : Fin (n - k) ≃o ((μ.cells \ δ.cells).map ⟨toLex, toLex.injective⟩) :=
    ((μ.cells \ δ.cells).map ⟨toLex, toLex.injective⟩).orderIsoOfFin
      ((Finset.card_map _).trans hsdiff_card)
  have heRem_mem : ∀ i : Fin (n - k), ofLex (eRem i).1 ∈ μ.cells \ δ.cells := fun i => by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 (eRem i).2
    simpa [← hxe] using hx
  let fn : Fin n → μ.cells := fun i =>
    if hi : i.val < k then ⟨(R.1 ⟨i.val, hi⟩).1, hsub (R.1 _).2⟩
    else ⟨ofLex (eRem ⟨i.val - k, by omega⟩).1, (Finset.mem_sdiff.1 (heRem_mem _)).1⟩
  have hbij : Function.Bijective fn := by
    refine (Fintype.bijective_iff_injective_and_card fn).2 ⟨?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · dsimp only [fn] at hij
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
        exact Fin.ext (Fin.mk.inj (R.1.injective (Subtype.ext (Subtype.mk.inj hij))))
      · dsimp only [fn] at hij
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
        have h1 : (R.1 ⟨i.val, hi⟩).1 = ofLex (eRem ⟨j.val - k, by omega⟩).1 := Subtype.mk.inj hij
        exact absurd (h1 ▸ (R.1 _).2) (Finset.mem_sdiff.1 (heRem_mem _)).2
      · dsimp only [fn] at hij
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
        have h1 : ofLex (eRem ⟨i.val - k, by omega⟩).1 = (R.1 ⟨j.val, hj⟩).1 := Subtype.mk.inj hij
        exact absurd (h1.symm ▸ (R.1 _).2) (Finset.mem_sdiff.1 (heRem_mem _)).2
      · dsimp only [fn] at hij
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
        have h1 : (eRem ⟨i.val - k, by omega⟩).1 = (eRem ⟨j.val - k, by omega⟩).1 := by
          have := Subtype.mk.inj hij
          exact congrArg toLex this
        have h2 := Fin.mk.inj (eRem.injective (Subtype.ext h1))
        exact Fin.ext (by omega)
    · rw [Fintype.card_fin, Fintype.card_coe]; exact hμ.symm
  let c : SYT n μ := ⟨Equiv.ofBijective fn hbij, fun i j hle => by
    change (fn i).1 ≤ (fn j).1 at hle
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · dsimp only [fn] at hle
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at hle
      exact Fin.le_def.2 (Fin.le_def.1 (R.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hle))
    · exact Fin.le_def.2 (by omega)
    · dsimp only [fn] at hle
      rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)] at hle
      exfalso
      have hmem : ofLex (eRem ⟨i.val - k, by omega⟩).1 ∈ δ.cells :=
        (YoungDiagram.mem_cells _).2 (δ.isLowerSet hle ((YoungDiagram.mem_cells _).1 (R.1 _).2))
      exact (Finset.mem_sdiff.1 (heRem_mem _)).2 hmem
    · dsimp only [fn] at hle
      rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)] at hle
      have hlex : (eRem ⟨i.val - k, by omega⟩).1 ≤ (eRem ⟨j.val - k, by omega⟩).1 := by
        simpa using Prod.Lex.toLex_mono hle
      have hle' := Fin.le_def.1 (eRem.le_iff_le.1 hlex)
      exact Fin.le_def.2 (by dsimp only at hle'; omega)⟩
  refine ⟨c, fun i l hil hl => ?_⟩
  change (fn i).1 = (R.1 l).1
  have hi : i.val < k := hil ▸ hl
  dsimp only [fn]; rw [dite_eq_left_of_eq_true (eq_true hi)]
  exact congrArg (fun j => (R.1 j).1) (Fin.ext hil)

/-- Restrict a standard tableau `c : SYT n μ` satisfying `Sh c k δ` to `SYT k (ofPartition δ)`. -/
private noncomputable def restrictSYT {k n : ℕ} {μ : YoungDiagram} {δ : Nat.Partition k}
    (hk : k ≤ n) (c : SYT n μ) (hS : Sh c k δ) :
    {Q : SYT k (YoungDiagram.ofPartition δ) // PA Q c k} := by
  let fn : Fin k → (YoungDiagram.ofPartition δ).cells := fun i =>
    ⟨cellOf c.1 ⟨i.val, by omega⟩, (hS ⟨i.val, by omega⟩).1 i.2⟩
  have hbij : Function.Bijective fn := by
    refine (Fintype.bijective_iff_injective_and_card fn).2 ⟨fun i j hij => ?_, ?_⟩
    · have h1 := cellOf_injective c.1 (Subtype.mk.inj hij)
      exact Fin.ext (Fin.mk.inj h1)
    · rw [Fintype.card_fin, Fintype.card_coe]; exact (YoungDiagram.card_ofPartition δ).symm
  let Q : SYT k (YoungDiagram.ofPartition δ) := ⟨Equiv.ofBijective fn hbij, fun i j hle => by
    change cellOf c.1 ⟨i.val, by omega⟩ ≤ cellOf c.1 ⟨j.val, by omega⟩ at hle
    exact Fin.le_def.2 (Fin.le_def.1 (c.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hle))⟩
  refine ⟨Q, fun i l hil hl => ?_⟩
  change cellOf c.1 i = (fn l).1
  dsimp only [fn]
  exact congrArg (cellOf c.1) (Fin.ext hil)

/-- Factor `Lvert` on `[p, p + L₁ + L₂)` into `[p, p + L₁)`, `[p + L₁, p + L₁ + L₂)`, and cross terms. -/
private theorem Lvert_split {n : ℕ} {μ : YoungDiagram} (p L₁ L₂ : ℕ) (h : p + (L₁ + L₂) ≤ n)
    (e : Fil n μ) :
    Lvert p (L₁ + L₂) h e =
      Lvert p L₁ (by omega) e * Lvert (p + L₁) L₂ (by omega) e *
        ∏ i : Fin L₁, ∏ j : Fin L₂,
          (1 - (cellCont (cellOf e ⟨p + L₁ + j.val, by omega⟩) -
            cellCont (cellOf e ⟨p + i.val, by omega⟩))⁻¹) := by
  unfold Lvert
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin L₁, ∏ j ∈ Finset.Ioi (Fin.castAdd L₂ i),
        (1 - (cellCont (cellOf e ⟨p + j.val, by omega⟩) -
          cellCont (cellOf e ⟨p + (Fin.castAdd L₂ i).val, by omega⟩))⁻¹) =
      (∏ i : Fin L₁, ∏ j ∈ Finset.Ioi i,
        (1 - (cellCont (cellOf e ⟨p + j.val, by omega⟩) -
          cellCont (cellOf e ⟨p + i.val, by omega⟩))⁻¹)) *
      (∏ i : Fin L₁, ∏ j : Fin L₂,
        (1 - (cellCont (cellOf e ⟨p + L₁ + j.val, by omega⟩) -
          cellCont (cellOf e ⟨p + i.val, by omega⟩))⁻¹)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIoi : Finset.Ioi (Fin.castAdd L₂ i) =
        ((Finset.Ioi i).image (Fin.castAdd L₂)) ∪ (Finset.univ.image (Fin.natAdd L₁)) := by
      ext x
      simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · intro hx
        by_cases h1 : x.val < L₁
        · exact Or.inl ⟨⟨x.val, h1⟩, hx, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨x.val - L₁, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, rfl⟩)
        · exact hj
        · simp; omega
    have hdisj : Disjoint ((Finset.Ioi i).image (Fin.castAdd L₂)) (Finset.univ.image (Fin.natAdd L₁)) := by
      rw [Finset.disjoint_left]
      rintro x h1 h2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.1 h2
      have := congrArg Fin.val hj2; simp at this; omega
    rw [hIoi, Finset.prod_union hdisj,
      Finset.prod_image (g := Fin.castAdd L₂) (fun _ _ _ _ heq => Fin.castAdd_injective _ _ heq),
      Finset.prod_image (g := Fin.natAdd L₁) (fun _ _ _ _ heq => Fin.natAdd_injective _ _ heq)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hidx : (⟨p + (Fin.natAdd L₁ j).val, by omega⟩ : Fin n) = ⟨p + L₁ + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx]; rfl
  have hright : ∏ i : Fin L₂, ∏ j ∈ Finset.Ioi (Fin.natAdd L₁ i),
        (1 - (cellCont (cellOf e ⟨p + j.val, by omega⟩) -
          cellCont (cellOf e ⟨p + (Fin.natAdd L₁ i).val, by omega⟩))⁻¹) =
      ∏ i : Fin L₂, ∏ j ∈ Finset.Ioi i,
        (1 - (cellCont (cellOf e ⟨p + L₁ + j.val, by omega⟩) -
          cellCont (cellOf e ⟨p + L₁ + i.val, by omega⟩))⁻¹) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_bij (fun j hj => ⟨j.val - L₁, by
        have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simp at this; omega⟩)
      (fun j hj => Finset.mem_Ioi.2 (Fin.lt_def.2 (by
        have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simp at this; dsimp only; omega)))
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := Fin.lt_def.1 (Finset.mem_Ioi.1 hj₁); simp at h1
        have h2 := Fin.lt_def.1 (Finset.mem_Ioi.1 hj₂); simp at h2
        have := Fin.mk.inj heq
        exact Fin.ext (by omega))
      (fun j hj => ⟨Fin.natAdd L₁ j,
        Finset.mem_Ioi.2 (Fin.lt_def.2 (by have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simp; omega)),
        Fin.ext (by simp)⟩)
      (fun j hj => by
        have h1 := Fin.lt_def.1 (Finset.mem_Ioi.1 hj); simp at h1
        have e1 : (⟨p + j.val, by omega⟩ : Fin n) = ⟨p + L₁ + (j.val - L₁), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have e2 : (⟨p + (Fin.natAdd L₁ i).val, by omega⟩ : Fin n) = ⟨p + L₁ + i.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e1, e2])
  rw [hleft, hright]; ring

/-- Any permutation fixing `[0, r)` pointwise has `rep n μ g c c' = 0` unless `c, c'` agree on `[0, r)`. -/
private theorem rep_eq_zero_of_ne_prefix {n r : ℕ} {μ : YoungDiagram} (hr : r ≤ n)
    (g : Perm (Fin n)) (hg : ∀ x : Fin n, x.val < r → g x = x) {c c' : SYT n μ}
    (hne : ¬ ∀ i : Fin n, i.val < r → c.1 i = c'.1 i) :
    rep n μ g c c' = 0 := by
  have hge : ∀ x : Fin n, r ≤ x.val → r ≤ (g x).val := by
    intro x hx; by_contra hlt
    have hgx := g.injective (hg (g x) (not_le.1 hlt))
    rw [hgx] at hlt; omega
  let σfun : Fin (n - r) → Fin (n - r) := fun i =>
    ⟨(g ⟨r + i.val, by have := i.2; omega⟩).val - r,
      by
        have hlt := (g ⟨r + i.val, by have := i.2; omega⟩).2
        have hlo := hge ⟨r + i.val, by have := i.2; omega⟩ (by simp)
        omega⟩
  have hσbij : Function.Bijective σfun := by
    refine (Fintype.bijective_iff_injective_and_card σfun).2 ⟨fun i₁ i₂ h12 => ?_, rfl⟩
    have h1 := hge ⟨r + i₁.val, by have := i₁.2; omega⟩ (by simp)
    have h2 := hge ⟨r + i₂.val, by have := i₂.2; omega⟩ (by simp)
    have hval := Fin.mk.inj h12
    have heq : g ⟨r + i₁.val, by have := i₁.2; omega⟩ = g ⟨r + i₂.val, by have := i₂.2; omega⟩ :=
      Fin.ext (by omega)
    exact Fin.ext (by have := Fin.mk.inj (g.injective heq); omega)
  let σ : Perm (Fin (n - r)) := Equiv.ofBijective σfun hσbij
  have hg_eq : g = segHom r (n - r) (by omega) σ := by
    ext x
    by_cases hx : x.val < r
    · rw [hg x hx, segHom_apply_not r (n - r) (by omega) σ (by simp [InSeg]; omega)]
    · have hx2 := x.2
      have hs := segHom_apply_seg (n := n) r (n - r) (by omega) σ ⟨x.val - r, by omega⟩
      have hx1 : (⟨r + (x.val - r), by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
      rw [hx1] at hs; rw [hs]
      change (g x).val = r + ((g ⟨r + (x.val - r), by omega⟩).val - r)
      rw [hx1]; have := hge x (not_lt.1 hx); omega
  have hrep : ∀ τ : Perm (Fin (n - r)), ∀ f : SYT n μ → ℚ,
      (∀ d, f d ≠ 0 → AgreeOut r (n - r) d.1 c'.1) →
      ∀ d, (rep n μ (segHom r (n - r) (by omega) τ) *ᵥ f) d ≠ 0 → AgreeOut r (n - r) d.1 c'.1 := by
    intro τ
    refine perm_induction (fun τ => ∀ f : SYT n μ → ℚ,
      (∀ d, f d ≠ 0 → AgreeOut r (n - r) d.1 c'.1) →
      ∀ d, (rep n μ (segHom r (n - r) (by omega) τ) *ᵥ f) d ≠ 0 → AgreeOut r (n - r) d.1 c'.1)
      (fun f hf d hd => hf d (by simpa using hd))
      (fun τ₁ τ₂ h₁ h₂ f hf d hd => by
        rw [map_mul, map_mul, ← Matrix.mulVec_mulVec] at hd
        exact h₁ _ (h₂ f hf) d hd)
      (fun i hi f hf d hd => by
        rw [segHom_swap, rep_swap, M_mulVec] at hd
        by_contra hna
        apply hd
        simp only [U, d.2, ite_true]
        have e1 : Seminormal.ext f d.1 = 0 := by
          simp only [Seminormal.ext, d.2, dite_true]
          by_contra h0; exact hna (hf d h0)
        have e2 : Seminormal.ext f (sw (r + i) (by omega) d.1) = 0 := by
          simp only [Seminormal.ext]; split_ifs with hs
          · by_contra h0
            exact hna ((agreeOut_sw d.1 (by omega) (by omega) (by omega)).symm.trans (hf ⟨_, hs⟩ h0))
          · rfl
        rw [e1, e2]; ring) τ
  by_contra hnz
  have hv : (rep n μ (segHom r (n - r) (by omega) σ) *ᵥ Pi.single c' 1) c ≠ 0 := by
    rw [← hg_eq]; simpa [Matrix.mulVec_single] using hnz
  have hag := hrep σ (Pi.single c' 1) (fun d hd => by
    have : d = c' := by by_contra h'; exact hd (by simp [h'])
    rw [this]; exact fun _ _ => rfl) c hv
  exact hne fun i hi => hag i (Or.inl hi)

/-- `SQ m p * rep (blockSwap (m - j) j)` vanishes unless the two tableaux agree on `[0, m - j)`. -/
private theorem SQ_mul_blockSwap_eq_zero_of_ne_prefix {n m p j : ℕ} {μ : YoungDiagram}
    (hmp : m + p ≤ n) (hjm : j ≤ m) {c c' : SYT n μ}
    (hne : ¬ ∀ i : Fin n, i.val < m - j → c.1 i = c'.1 i) :
    (SQ (μ := μ) m p hmp * rep n μ (Cone.blockSwap (m - j) j)) c c' = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hcd : ∀ i : Fin n, i.val < m - j → c.1 i = d.1 i
  · have hdc' : ¬ ∀ i : Fin n, i.val < m - j → d.1 i = c'.1 i :=
      fun h => hne fun i hi => (hcd i hi).trans (h i hi)
    rw [rep_eq_zero_of_ne_prefix (by omega) (Cone.blockSwap (m - j) j)
      (fun x hx => blockSwap_out x (Or.inl hx)) hdc', mul_zero]
  · have hag : ¬ AgreeOut m p c.1 d.1 := fun h => hcd fun i hi => h i (Or.inl (by omega))
    rw [SQ_eq_zero_of_not_agreeOut m p hmp hag, zero_mul]

/-- `Pj (dRQ R') β'` commutes with `SQ a s` when `a + s = m`. -/
private theorem Pj_comm_SQ_left {n a s : ℕ} {μ γD : YoungDiagram}
    (h : a + s ≤ n) (R' : SYT a γD) (β' : Nat.Partition (a + s)) :
    Pj (μ := μ) (dRQ R') β' * SQ a s h = SQ a s h * Pj (μ := μ) (dRQ R') β' := by
  refine SQ_comm (n := n) (p := a) (L := s) h _ fun i hi => ?_
  ext c c'
  simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hM : M (μ := μ) (a + i) (by omega) c c' = 0
  · simp [hM]
  · have hcc : c' = c ∨ c'.1 = sw (a + i) (by omega) c.1 := by
      by_contra h'; push Not at h'
      exact hM (by simp [M, h'.1, h'.2])
    rcases hcc with rfl | hsw
    · ring
    · have hd := prefInv_dRQ (n := n) (μ := μ) R' (a + i) (by omega) c c' (by omega) hsw
      have hsh : Sh c' (a + s) β' ↔ Sh c (a + s) β' := by
        have hag := agreeOut_sw c.1 (by omega : a + i + 1 < n) (by omega : a ≤ a + i) (by omega : a + i + 1 < a + s)
        have hS := hag.cellsIn_eq
        constructor <;> intro hS' l
        · by_cases hl : l.val < a + s
          · have : cellOf c.1 l ∈ (YoungDiagram.ofPartition β').cells := by
              by_cases hla : l.val < a
              · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inl hla)
                change (c.1 l).1 ∈ _; rw [← heq]; exact (hS' l).1 hl
              · have hmem : cellOf c.1 l ∈ cellsIn c'.1 a s := by
                  rw [hsw, hS]; exact mem_cellsIn.2 ⟨l, ⟨by omega, hl⟩, rfl⟩
                obtain ⟨j, hj, hjl⟩ := mem_cellsIn.1 hmem
                rw [← hjl]; exact (hS' j).1 hj.2
            exact iff_of_true hl this
          · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inr (by omega))
            simpa [cellOf, heq] using hS' l
        · by_cases hl : l.val < a + s
          · have : cellOf c'.1 l ∈ (YoungDiagram.ofPartition β').cells := by
              by_cases hla : l.val < a
              · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inl hla)
                change (c'.1 l).1 ∈ _; rw [heq]; exact (hS' l).1 hl
              · have hmem : cellOf c'.1 l ∈ cellsIn c.1 a s := by
                  rw [← hS, ← hsw]; exact mem_cellsIn.2 ⟨l, ⟨by omega, hl⟩, rfl⟩
                obtain ⟨j, hj, hjl⟩ := mem_cellsIn.1 hmem
                rw [← hjl]; exact (hS' j).1 hj.2
            exact iff_of_true hl this
          · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inr (by omega))
            simpa [cellOf, heq] using hS' l
      simp only [hd, hsh]; ring

/-- `Pj (dRQ R') β'` commutes with `SQ (a + s) p`. -/
private theorem Pj_comm_SQ_right {n a s p : ℕ} {μ γD : YoungDiagram}
    (h : a + s + p ≤ n) (R' : SYT a γD) (β' : Nat.Partition (a + s)) :
    Pj (μ := μ) (dRQ R') β' * SQ (a + s) p h = SQ (a + s) p h * Pj (μ := μ) (dRQ R') β' := by
  refine SQ_comm (n := n) (p := a + s) (L := p) h _ fun i hi => ?_
  ext c c'
  simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hM : M (μ := μ) (a + s + i) (by omega) c c' = 0
  · simp [hM]
  · have hcc : c' = c ∨ c'.1 = sw (a + s + i) (by omega) c.1 := by
      by_contra h'; push Not at h'
      exact hM (by simp [M, h'.1, h'.2])
    rcases hcc with rfl | hsw
    · ring
    · have hd := prefInv_dRQ (n := n) (μ := μ) R' (a + s + i) (by omega) c c' (by omega) hsw
      have hsh : Sh c' (a + s) β' ↔ Sh c (a + s) β' := by
        have hag := agreeOut_sw (p := a + s) (L := p) c.1 (by omega : a + s + i + 1 < n) (by omega) (by omega)
        constructor <;> intro hS' l
        · by_cases hl : l.val < a + s
          · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inl hl)
            simpa [cellOf, heq] using hS' l
          · have hmem : ¬ cellOf c.1 l ∈ (YoungDiagram.ofPartition β').cells := fun hmem => by
              have hmem' : cellOf c.1 l ∈ cellsIn c'.1 (a + s) p := by
                rw [hsw, hag.cellsIn_eq]
                by_cases hlt : l.val < a + s + p
                · exact mem_cellsIn.2 ⟨l, ⟨by omega, hlt⟩, rfl⟩
                · exfalso
                  have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inr (by omega))
                  have := (hS' l).2 (by simpa [cellOf, heq] using hmem)
                  omega
              obtain ⟨j, hj, hjl⟩ := mem_cellsIn.1 hmem'
              have := (hS' j).2 (hjl ▸ hmem); omega
            exact iff_of_false hl hmem
        · by_cases hl : l.val < a + s
          · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inl hl)
            simpa [cellOf, heq] using hS' l
          · have hmem : ¬ cellOf c'.1 l ∈ (YoungDiagram.ofPartition β').cells := fun hmem => by
              by_cases hlt : l.val < a + s + p
              · have hmem' : cellOf c'.1 l ∈ cellsIn c.1 (a + s) p := by
                  rw [← hag.cellsIn_eq, ← hsw]; exact mem_cellsIn.2 ⟨l, ⟨by omega, hlt⟩, rfl⟩
                obtain ⟨j, hj, hjl⟩ := mem_cellsIn.1 hmem'
                have := (hS' j).2 (hjl ▸ hmem); omega
              · have heq : c'.1 l = c.1 l := by rw [hsw]; exact hag l (Or.inr (by omega))
                have := (hS' l).2 (by simpa [cellOf, heq] using hmem)
                omega
            exact iff_of_false hl hmem
      simp only [hd, hsh]; ring

/-- Transpose-cells helper: `(ofPartition p.conjugate).cells = (ofPartition p).cells.image Prod.swap`. -/
private theorem cells_conjugate_eq_image_swap {m : ℕ} (p : Nat.Partition m) :
    (YoungDiagram.ofPartition p.conjugate).cells =
      (YoungDiagram.ofPartition p).cells.image Prod.swap := by
  have htr : YoungDiagram.ofPartition p.conjugate = (YoungDiagram.ofPartition p).transpose := by
    simp [Nat.Partition.conjugate]
  rw [htr]
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Finset.mem_image, Prod.swap,
    Prod.mk.injEq]
  exact ⟨fun h => ⟨(j, i), h, rfl, rfl⟩,
    fun ⟨⟨a, b⟩, hab, h1, h2⟩ => by subst h1; subst h2; exact hab⟩

/-- Cast a partition across an equality of sizes. -/
private def partCast {a b : ℕ} (h : a = b) (p : Nat.Partition a) : Nat.Partition b := h ▸ p

private theorem ofPartition_partCast {a b : ℕ} (h : a = b) (p : Nat.Partition a) :
    YoungDiagram.ofPartition (partCast h p) = YoungDiagram.ofPartition p := by
  subst h; rfl

private def castSYT {k : ℕ} {D₁ D₂ : YoungDiagram} (h : D₁ = D₂) (T : SYT k D₁) : SYT k D₂ :=
  h ▸ T

private theorem cellOf_castSYT {k : ℕ} {D₁ D₂ : YoungDiagram} (h : D₁ = D₂) (T : SYT k D₁)
    (i : Fin k) : cellOf (castSYT h T).1 i = cellOf T.1 i := by
  subst h; rfl

private theorem SQ_mul_self {n p L : ℕ} {μ : YoungDiagram} (h : p + L ≤ n) :
    SQ (μ := μ) p L h * SQ (μ := μ) p L h = SQ (μ := μ) p L h := by
  conv_lhs =>
    arg 1
    rw [show SQ (μ := μ) p L h = ∑ σ : Perm (Fin L),
      (((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ)) • rep n μ (segHom p L h σ) from rfl]
  rw [Finset.sum_mul]
  have hterm : ∑ σ : Perm (Fin L),
      ((((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ)) • rep n μ (segHom p L h σ)) * SQ (μ := μ) p L h =
      ∑ σ : Perm (Fin L),
        (((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ)) • SQ (μ := μ) p L h :=
    Finset.sum_congr rfl fun σ _ => by
      rw [Matrix.smul_mul, rep_segHom_mul_SQ (n := n) (p := p) (L := L) (μ := μ) h σ, smul_smul]
  rw [hterm, ← Finset.sum_smul]
  have h1 : ∑ σ : Perm (Fin L),
      ((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ) = 1 := by
    have hterm1 : ∀ σ : Perm (Fin L),
        ((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ) =
        1 / (L.factorial : ℚ) := fun σ => by
      rw [div_mul_eq_mul_div, sign_mul_self_rat]
    rw [Finset.sum_congr rfl fun σ _ => hterm1 σ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have : (L.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero L)
    field_simp
  rw [h1, one_smul]

open Classical in
/-- Auxiliary trace value for any subset `S` (zero when `S` is not a legal horizontal removal of `β`). -/
private noncomputable def vertSwapTraceVal {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n) (S : Finset (ℕ × ℕ)) : ℚ :=
  if hS : IsHorizRemoval (YoungDiagram.ofPartition β) S then
    let m := n - p
    let s := S.card
    have hsm : s ≤ m := by
      have h1 : S.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hS.1
      rw [YoungDiagram.card_ofPartition] at h1; exact h1
    let r := m - s
    have hδD : hS.sdiffDiagram.card = r := by
      simp only [IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hS.1,
        YoungDiagram.card_ofPartition, r, m, s]
    let δ' : Nat.Partition r := (hS.sdiffDiagram.toPartition hδD).conjugate
    let R_S : SYT r (YoungDiagram.ofPartition δ') := ⟨tabCell δ', isStd_tabCell δ'⟩
    let β'S : Nat.Partition (r + s) := partCast (by omega : m = r + s) β.conjugate
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν.conjugate) (dRQ R_S) β'S *
      SQ m p (by omega) * rep n (YoungDiagram.ofPartition ν.conjugate) (Cone.blockSwap r s))
  else 0

open Classical in
/-- Helper: characterization of `cellsIn` on `[aS, m)`, `[m, n)`, `[aS, n)` for tableaux in the `P`-slice. -/
private theorem slice_cells_of_horizStrip {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    {aS s : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose)
    (c : SYT n (YoungDiagram.ofPartition ν.conjugate))
    (hPA : PA R_S c aS) (hSh : Sh c (aS + s) β'S) :
    cellsIn c.1 aS s = S.image Prod.swap ∧
    cellsIn c.1 (n - p) p = ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells).image Prod.swap ∧
    cellsIn c.1 aS (s + p) = S.image Prod.swap ∪
      ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells).image Prod.swap := by
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  let X := νD.cells \ βD.cells
  have hμ_tr : μ = νD.transpose := by simp [μ, νD, Nat.Partition.conjugate]
  have hβ'S_sub_μ : (YoungDiagram.ofPartition β'S).cells ⊆ μ.cells := by
    rw [hβ'S_eq, hμ_tr]; exact (IsHorizStrip.iff_transpose_noHoriz.1 hstrip).1
  have hS'_eq : (YoungDiagram.ofPartition β'S).cells \ (YoungDiagram.ofPartition δ').cells =
      S.image Prod.swap := by
    rw [hδ'_cells, hβ'S_eq]
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Finset.mem_image, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(j, i), ?_, rfl, rfl⟩
      by_contra hnot
      exact h2 ⟨(j, i), ⟨(YoungDiagram.mem_cells _).2 h1, hnot⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, hSmem, rfl, rfl⟩
      refine ⟨(YoungDiagram.mem_cells _).1 (hS.1 hSmem), ?_⟩
      rintro ⟨⟨u', v'⟩, ⟨_, hnot⟩, h1, h2⟩
      subst h1; subst h2; exact hnot hSmem
  have hX'_eq : μ.cells \ (YoungDiagram.ofPartition β'S).cells = X.image Prod.swap := by
    rw [hμ_tr, hβ'S_eq]
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Finset.mem_image, Prod.swap, Prod.mk.injEq, X]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(j, i), ⟨(YoungDiagram.mem_cells _).2 h1, fun hb => h2 ((YoungDiagram.mem_cells _).1 hb)⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨(YoungDiagram.mem_cells _).1 h1, fun hb => h2 ((YoungDiagram.mem_cells _).2 hb)⟩
  have hsh_aS : Sh c aS δ' := by
    intro i; constructor
    · intro hi; rw [hPA i ⟨i.val, hi⟩ rfl hi]; exact (R_S.1 _).2
    · intro hmem
      let j0 := R_S.1.symm ⟨cellOf c.1 i, hmem⟩
      have h1 := hPA ⟨j0.val, by omega⟩ j0 rfl j0.2
      have h2 : cellOf R_S.1 j0 = cellOf c.1 i := congrArg Subtype.val (Equiv.apply_symm_apply R_S.1 _)
      have h3 := cellOf_injective c.1 (h1.trans h2)
      rw [← h3]; exact j0.2
  have h1 : cellsIn c.1 aS s = S.image Prod.swap := by
    rw [← hS'_eq]; ext x
    simp only [mem_cellsIn, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨(hSh i).1 hi2, fun hm => by have := (hsh_aS i).2 hm; omega⟩
    · rintro ⟨hm1, hm2⟩
      obtain ⟨i, hi⟩ := exists_cellOf c.1 ((YoungDiagram.mem_cells _).1 (hβ'S_sub_μ hm1))
      exact ⟨i, ⟨by by_contra hlt; exact hm2 (hi ▸ (hsh_aS i).1 (not_le.1 hlt)),
        (hSh i).2 (hi ▸ hm1)⟩, hi⟩
  have h2 : cellsIn c.1 (n - p) p = X.image Prod.swap := by
    rw [← hX'_eq]; ext x
    simp only [mem_cellsIn, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨(YoungDiagram.mem_cells _).2 (cellOf_mem c.1 i),
        fun hm => by have := (hSh i).2 hm; omega⟩
    · rintro ⟨hm1, hm2⟩
      obtain ⟨i, hi⟩ := exists_cellOf c.1 ((YoungDiagram.mem_cells _).1 hm1)
      exact ⟨i, ⟨by by_contra hlt; exact hm2 (hi ▸ (hSh i).1 (by omega)), by have := i.2; omega⟩, hi⟩
  have h3 : cellsIn c.1 aS (s + p) = S.image Prod.swap ∪ X.image Prod.swap := by
    rw [← h1, ← h2]; ext x
    simp only [mem_cellsIn, Finset.mem_union]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      by_cases him : i.val < n - p
      · exact Or.inl ⟨i, ⟨hi1, by omega⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
      · exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
  exact ⟨h1, h2, h3⟩

open Classical in
/-- Helper: sum of `Lvert aS s * Lvert m p` over the `P`-slice equals `s! * p!`. -/
private theorem sum_Lvert_prod_slice {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    {aS s : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose) :
    ∑ c ∈ Finset.univ.filter (fun c : SYT n (YoungDiagram.ofPartition ν.conjugate) =>
        PA R_S c aS ∧ Sh c (aS + s) β'S),
      Lvert aS s (by omega) c.1 * Lvert (n - p) p (by omega) c.1 =
      (s.factorial : ℚ) * (p.factorial : ℚ) := by
  let m := n - p
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  let X := νD.cells \ βD.cells
  have hμ_tr : μ = νD.transpose := by simp [μ, νD, Nat.Partition.conjugate]
  have hβ'S_sub_μ : (YoungDiagram.ofPartition β'S).cells ⊆ μ.cells := by
    rw [hβ'S_eq, hμ_tr]; exact (IsHorizStrip.iff_transpose_noHoriz.1 hstrip).1
  have hδ'_sub_β'S : (YoungDiagram.ofPartition δ').cells ⊆ (YoungDiagram.ofPartition β'S).cells := by
    rw [hδ'_cells, hβ'S_eq]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy).1))
  have hS'_eq : (YoungDiagram.ofPartition β'S).cells \ (YoungDiagram.ofPartition δ').cells =
      S.image Prod.swap := by
    rw [hδ'_cells, hβ'S_eq]
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Finset.mem_image, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(j, i), ?_, rfl, rfl⟩
      by_contra hnot
      exact h2 ⟨(j, i), ⟨(YoungDiagram.mem_cells _).2 h1, hnot⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, hSmem, rfl, rfl⟩
      refine ⟨(YoungDiagram.mem_cells _).1 (hS.1 hSmem), ?_⟩
      rintro ⟨⟨u', v'⟩, ⟨_, hnot⟩, h1, h2⟩
      subst h1; subst h2; exact hnot hSmem
  have hS'_nh : NoHoriz (S.image Prod.swap) := hS.transpose_noHoriz
  have hX'_nh : NoHoriz (X.image Prod.swap) := hstrip.transpose_noHoriz
  let fibM : Finset (SYT m (YoungDiagram.ofPartition β'S)) :=
    Finset.univ.filter fun cm => PA R_S cm aS
  have hβ'S_card : (YoungDiagram.ofPartition β'S).card = m := by
    rw [YoungDiagram.card_ofPartition]; omega
  have hδ'_card : (YoungDiagram.ofPartition δ').card = aS := YoungDiagram.card_ofPartition δ'
  let cm0 := extendSYT (by omega : aS ≤ m) hδ'_card hβ'S_card hδ'_sub_β'S R_S
  have hβc_eq : YoungDiagram.ofPartition β.conjugate = YoungDiagram.ofPartition β'S := by
    rw [hβ'S_eq]; simp [Nat.Partition.conjugate]
  have hSh_cast : ∀ c : SYT n μ, Sh c (aS + s) β'S → Sh c m β.conjugate := fun c hSh i => by
    have h1 := hSh i
    rw [← hβc_eq] at h1
    simpa [haS] using h1
  let toCM : SYT n μ → Option (SYT m (YoungDiagram.ofPartition β'S)) := fun c =>
    if hc : Sh c (aS + s) β'S then
      some (castSYT hβc_eq (restrictSYT (by omega : m ≤ n) c (hSh_cast c hc)).1)
    else none
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S),
      toCM c ∈ fibM.image some := by
    intro c hc
    have hch := (Finset.mem_filter.1 hc).2
    refine Finset.mem_image.2 ⟨castSYT hβc_eq (restrictSYT (by omega : m ≤ n) c (hSh_cast c hch.2)).1, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i l hil hl => ?_⟩
      have hPA_Q := (restrictSYT (by omega : m ≤ n) c (hSh_cast c hch.2)).2
      have h1 := hPA_Q ⟨i.val, by omega⟩ i rfl i.2
      have h2 := hch.1 ⟨i.val, by omega⟩ l hil hl
      rw [cellOf_castSYT]; exact h1.symm.trans h2
    · simp [toCM, hch.2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hinner : ∀ cm ∈ fibM,
      ∑ c ∈ (Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S)).filter
        (fun c => toCM c = some cm),
        Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1 =
      Lvert aS s (by omega) cm.1 * (p.factorial : ℚ) := by
    intro cm hcm
    have hcm_PA : PA R_S cm aS := (Finset.mem_filter.1 hcm).2
    let c0 := extendSYT (by omega : m ≤ n) hβ'S_card (YoungDiagram.card_ofPartition ν.conjugate)
      hβ'S_sub_μ cm
    have hfilt_eq : (Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S)).filter
        (fun c => toCM c = some cm) =
        Finset.univ.filter (fun c : SYT n μ => AgreeOut m p c.1 c0.1.1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hSh⟩, hto⟩ i hi
        have him : i.val < m := by have := i.2; omega
        simp only [toCM, hSh, dite_true, Option.some.injEq] at hto
        have hPA_Q := (restrictSYT (by omega : m ≤ n) c (hSh_cast c hSh)).2
        have hcell_eq : cellOf (restrictSYT (by omega : m ≤ n) c (hSh_cast c hSh)).1.1 ⟨i.val, him⟩ =
            cellOf cm.1 ⟨i.val, him⟩ := by
          rw [← hto, cellOf_castSYT]
        apply Subtype.ext
        change cellOf c.1 i = cellOf c0.1.1 i
        exact ((hPA_Q i ⟨i.val, him⟩ rfl him).trans hcell_eq).trans (c0.2 i ⟨i.val, him⟩ rfl him).symm
      · intro hag
        have hPA_cm : PA cm c m := fun i l hil hl => by
          have hag_i := hag i (Or.inl (hil ▸ hl))
          change (c.1 i).1 = cellOf cm.1 l
          rw [hag_i]; exact c0.2 i l hil hl
        have hPA_RS : PA R_S c aS := fun i l hil hl =>
          (hPA_cm i ⟨i.val, by omega⟩ rfl (by omega)).trans (hcm_PA ⟨i.val, by omega⟩ l hil hl)
        have hSh : Sh c (aS + s) β'S := fun i => by
          constructor
          · intro hi; rw [hPA_cm i ⟨i.val, by omega⟩ rfl (by omega)]; exact (cm.1 _).2
          · intro hmem
            let l := cm.1.symm ⟨cellOf c.1 i, hmem⟩
            have h1 := hPA_cm ⟨l.val, by omega⟩ l rfl l.2
            have h2 : cellOf cm.1 l = cellOf c.1 i := congrArg Subtype.val (Equiv.apply_symm_apply cm.1 _)
            have h3 := cellOf_injective c.1 (h1.trans h2)
            have hval := congrArg Fin.val h3
            have hl2 := l.2; dsimp only at hval; omega
        refine ⟨⟨hPA_RS, hSh⟩, ?_⟩
        simp only [toCM, hSh, dite_true, Option.some.injEq]
        apply Subtype.ext; apply Equiv.ext; intro l; apply Subtype.ext
        change cellOf (castSYT hβc_eq (restrictSYT (by omega : m ≤ n) c (hSh_cast c hSh)).1).1 l = cellOf cm.1 l
        rw [cellOf_castSYT]
        exact ((restrictSYT (by omega : m ≤ n) c (hSh_cast c hSh)).2 ⟨l.val, by omega⟩ l rfl l.2).symm.trans
          (hPA_cm ⟨l.val, by omega⟩ l rfl l.2)
    rw [hfilt_eq]
    have hLvert_eq : ∀ c ∈ Finset.univ.filter (fun c : SYT n μ => AgreeOut m p c.1 c0.1.1),
        Lvert aS s (by omega) c.1 = Lvert aS s (by omega) cm.1 := by
      intro c hc
      have hag := (Finset.mem_filter.1 hc).2
      unfold Lvert
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have hcell : ∀ t : Fin s, cellOf c.1 ⟨aS + t.val, by omega⟩ = cellOf cm.1 ⟨aS + t.val, by omega⟩ := fun t => by
        have h1 := hag ⟨aS + t.val, by omega⟩ (Or.inl (by dsimp only; omega))
        change (c.1 _).1 = _; rw [h1]; exact c0.2 _ ⟨aS + t.val, by omega⟩ rfl (by dsimp only; omega)
      rw [hcell i, hcell j]
    rw [Finset.sum_congr rfl fun c hc => by rw [hLvert_eq c hc], ← Finset.mul_sum]
    have hnh0 : NoHoriz (cellsIn c0.1.1 m p) := by
      have hPA0 : PA R_S c0.1 aS := fun i l hil hl =>
        (c0.2 i ⟨i.val, by omega⟩ rfl (by omega)).trans (hcm_PA ⟨i.val, by omega⟩ l hil hl)
      have hSh0 : Sh c0.1 (aS + s) β'S := fun i => by
        constructor
        · intro hi; rw [c0.2 i ⟨i.val, by omega⟩ rfl (by omega)]; exact (cm.1 _).2
        · intro hmem
          let l := cm.1.symm ⟨cellOf c0.1.1 i, hmem⟩
          have h1 := c0.2 ⟨l.val, by omega⟩ l rfl l.2
          have h2 : cellOf cm.1 l = cellOf c0.1.1 i := congrArg Subtype.val (Equiv.apply_symm_apply cm.1 _)
          have h3 := cellOf_injective c0.1.1 (h1.trans h2)
          have hval := congrArg Fin.val h3
          have hl2 := l.2; dsimp only at hval; omega
      rw [(slice_cells_of_horizStrip hp β ν hstrip S hS hsdef haS δ' hδ'_cells R_S β'S hβ'S_eq c0.1 hPA0 hSh0).2.1]
      exact hX'_nh
    rw [sum_Lvert_fibre (by omega) c0.1 hnh0]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hfibM_eq : fibM = Finset.univ.filter (fun cm : SYT m (YoungDiagram.ofPartition β'S) =>
      AgreeOut aS s cm.1 cm0.1.1) := by
    ext cm; simp only [fibM, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hPA i hi
      have hlt : i.val < aS := by have := i.2; omega
      apply Subtype.ext; change cellOf cm.1 i = cellOf cm0.1.1 i
      exact (hPA i ⟨i.val, hlt⟩ rfl hlt).trans (cm0.2 i ⟨i.val, hlt⟩ rfl hlt).symm
    · intro hag i l hil hl
      have h1 := hag i (Or.inl (hil ▸ hl))
      change (cm.1 i).1 = _; rw [h1]; exact cm0.2 i l hil hl
  rw [hfibM_eq]
  have hcm0_nh : NoHoriz (cellsIn cm0.1.1 aS s) := by
    have hcells : cellsIn cm0.1.1 aS s = S.image Prod.swap := by
      rw [← hS'_eq]; ext x
      simp only [mem_cellsIn, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hi1, _⟩, rfl⟩
        refine ⟨(cm0.1.1 i).2, fun hmem => ?_⟩
        let l := R_S.1.symm ⟨cellOf cm0.1.1 i, hmem⟩
        have h1 := cm0.2 ⟨l.val, by omega⟩ l rfl l.2
        have h2 : cellOf R_S.1 l = cellOf cm0.1.1 i := congrArg Subtype.val (Equiv.apply_symm_apply R_S.1 _)
        have h3 := cellOf_injective cm0.1.1 (h1.trans h2)
        have hval := congrArg Fin.val h3
        have hl2 := l.2; dsimp only at hval; omega
      · rintro ⟨hm1, hm2⟩
        obtain ⟨i, hi⟩ := exists_cellOf cm0.1.1 ((YoungDiagram.mem_cells _).1 hm1)
        refine ⟨i, ⟨?_, by have := i.2; omega⟩, hi⟩
        by_contra hlt
        exact hm2 (hi ▸ (cm0.2 i ⟨i.val, not_le.1 hlt⟩ rfl (not_le.1 hlt)).symm ▸ (R_S.1 _).2)
    rw [hcells]; exact hS'_nh
  rw [sum_Lvert_fibre (by omega) cm0.1 hcm0_nh]

open Classical in
/-- **Way 1** trace evaluation: `C(s + p, s) * Tr(P * SL * SR * SLR * SL * SR) = ∏_{z ∈ S} f_X(z)`. -/
private theorem trace_way1_markedSwap {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    {aS s : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose) :
    (((s + p).choose s : ℚ)) *
      Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν.conjugate) (dRQ R_S) β'S *
        SQ (n := n) aS s (by omega) * SQ (n := n) (n - p) p (by omega) *
        SQ (n := n) aS (s + p) (by omega) *
        SQ (n := n) aS s (by omega) * SQ (n := n) (n - p) p (by omega)) =
      ∏ z ∈ S, horizStripFactor ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells) z := by
  let m := n - p
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  let X := νD.cells \ βD.cells
  let P : Matrix (SYT n μ) (SYT n μ) ℚ := Pj (μ := μ) (dRQ R_S) β'S
  let SL : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) aS s (by omega)
  let SR : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) m p (by omega)
  let SLR : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) aS (s + p) (by omega)
  have hS'_nh : NoHoriz (S.image Prod.swap) := hS.transpose_noHoriz
  have hX'_nh : NoHoriz (X.image Prod.swap) := hstrip.transpose_noHoriz
  have hSL_sq : SL * SL = SL := SQ_mul_self (by omega)
  have hSR_sq : SR * SR = SR := SQ_mul_self (by omega)
  have hP_SL : P * SL = SL * P := Pj_comm_SQ_left (by omega) R_S β'S
  have hP_SR : P * SR = SR * P := by
    have h1 := Pj_comm_SQ_right (n := n) (μ := μ) (a := aS) (s := s) (p := p) (by omega) R_S β'S
    have hsq_eq : SQ (n := n) (μ := μ) (aS + s) p (by omega) = SR := by
      simp only [SR]; congr 1
    rwa [hsq_eq] at h1
  have hSL_SR : SL * SR = SR * SL := by
    refine SQ_comm (n := n) (p := m) (L := p) (by omega) SL fun i hi => ?_
    symm
    refine SQ_comm (n := n) (p := aS) (L := s) (by omega) _ fun l hl => ?_
    exact M_comm_far (n := n) (by omega) (by omega) (Or.inr (by omega))
  have hslice_cells := slice_cells_of_horizStrip hp β ν hstrip S hS hsdef haS δ' hδ'_cells R_S β'S hβ'S_eq
  have hsum_slice := sum_Lvert_prod_slice hp β ν hstrip S hS hsdef haS δ' hδ'_cells R_S β'S hβ'S_eq
  change (((s + p).choose s : ℚ)) * Matrix.trace (P * SL * SR * SLR * SL * SR) =
    ∏ z ∈ S, horizStripFactor X z
  have htr_simp : Matrix.trace (P * SL * SR * SLR * SL * SR) =
      Matrix.trace (P * SL * SR * SLR) := by
    have h1 : Matrix.trace (P * SL * SR * SLR * SL * SR) =
        Matrix.trace ((SL * SR) * (P * SL * SR) * SLR) := by
      calc Matrix.trace (P * SL * SR * SLR * SL * SR)
          = Matrix.trace ((P * SL * SR * SLR) * (SL * SR)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((SL * SR) * (P * SL * SR * SLR)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((SL * SR) * (P * SL * SR) * SLR) := by simp only [Matrix.mul_assoc]
    have h2 : (SL * SR) * (P * SL * SR) = P * SL * SR := by
      calc SL * SR * (P * SL * SR)
          = SL * (SR * P) * SL * SR := by simp only [Matrix.mul_assoc]
        _ = (SL * P) * (SR * SL) * SR := by rw [← hP_SR]; simp only [Matrix.mul_assoc]
        _ = P * (SL * SL) * (SR * SR) := by rw [← hP_SL, ← hSL_SR]; simp only [Matrix.mul_assoc]
        _ = P * SL * SR := by rw [hSL_sq, hSR_sq]
    rw [h1, h2]
  rw [htr_simp]
  have hPSR_entry : ∀ c c' : SYT n μ,
      (P * SL * SR) c c' =
        if PA R_S c aS ∧ Sh c (aS + s) β'S ∧ PA R_S c' aS ∧ Sh c' (aS + s) β'S then
          Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) *
            (Lvert m p (by omega) c'.1 / (p.factorial : ℚ))
        else 0 := by
    intro c c'
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single c]
    swap
    · intro d _ hd; simp [P, Pj, PrQ, Matrix.diagonal_apply_ne _ hd.symm]
    swap
    · simp
    simp only [P, Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dRQ]
    by_cases hc : PA R_S c aS ∧ Sh c (aS + s) β'S
    · simp only [hc.1, hc.2, ite_true, one_mul]
      rw [Matrix.mul_apply]
      by_cases hc' : PA R_S c' aS ∧ Sh c' (aS + s) β'S
      · simp only [hc', and_self, ite_true]
        let dfn : Fin n → μ.cells := fun i => if i.val < m then c'.1 i else c.1 i
        have hdbij : Function.Bijective dfn := by
          refine (Fintype.bijective_iff_injective_and_card dfn).2 ⟨?_,
            by rw [Fintype.card_fin, ← Fintype.card_congr c.1, Fintype.card_fin]⟩
          intro i j hij
          by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · simp only [dfn, hi, hj, ite_true] at hij; exact c'.1.injective hij
          · simp only [dfn, hi, hj, ite_true, ite_false] at hij
            have hmem : cellOf c.1 j ∈ (YoungDiagram.ofPartition β'S).cells := by
              change (c.1 j).1 ∈ _; rw [← hij]; exact (hc'.2 i).1 (by omega)
            have := (hc.2 j).2 hmem; omega
          · simp only [dfn, hi, hj, ite_true, ite_false] at hij
            have hmem : cellOf c.1 i ∈ (YoungDiagram.ofPartition β'S).cells := by
              change (c.1 i).1 ∈ _; rw [hij]; exact (hc'.2 j).1 (by omega)
            have := (hc.2 i).2 hmem; omega
          · simp only [dfn, hi, hj, ite_false] at hij; exact c.1.injective hij
        let d0 : SYT n μ := ⟨Equiv.ofBijective dfn hdbij, fun i j hle => by
          change (dfn i).1 ≤ (dfn j).1 at hle
          by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · simp only [dfn, hi, hj, ite_true] at hle; exact c'.2 i j hle
          · exact Fin.le_def.2 (by omega)
          · simp only [dfn, hi, hj, ite_true, ite_false] at hle
            exfalso
            have hmem : cellOf c.1 i ∈ (YoungDiagram.ofPartition β'S).cells :=
              (YoungDiagram.mem_cells _).2 ((YoungDiagram.ofPartition β'S).isLowerSet hle
                ((YoungDiagram.mem_cells _).1 ((hc'.2 j).1 (by omega))))
            have := (hc.2 i).2 hmem; omega
          · simp only [dfn, hi, hj, ite_false] at hle; exact c.2 i j hle⟩
        rw [Finset.sum_eq_single d0]
        · have hag1 : AgreeOut aS s c.1 d0.1 := fun i hi => by
            change c.1 i = dfn i
            rcases hi with hlt | hge
            · simp only [dfn, show i.val < m by omega, ite_true]
              apply Subtype.ext; change cellOf c.1 i = cellOf c'.1 i
              exact (hc.1 i ⟨i.val, hlt⟩ rfl hlt).trans (hc'.1 i ⟨i.val, hlt⟩ rfl hlt).symm
            · simp only [dfn, show ¬(i.val < m) by omega, ite_false]
          have hag2 : AgreeOut m p d0.1 c'.1 := fun i hi => by
            change dfn i = c'.1 i
            have him : i.val < m := by have := i.2; omega
            simp only [dfn, him, ite_true]
          have hnh1 : NoHoriz (cellsIn c.1 aS s) := (hslice_cells c hc.1 hc.2).1 ▸ hS'_nh
          have hnh2 : NoHoriz (cellsIn d0.1 m p) := by
            have hcells : cellsIn d0.1 m p = cellsIn c.1 m p := by
              ext x; simp only [mem_cellsIn]
              refine exists_congr fun i => and_congr_right fun hi => ?_
              change (dfn i).1 = x ↔ cellOf c.1 i = x
              simp [dfn, show ¬(i.val < m) by omega, cellOf]
            rw [hcells, (hslice_cells c hc.1 hc.2).2.1]; exact hX'_nh
          have hLd0 : Lvert aS s (by omega) d0.1 = Lvert aS s (by omega) c'.1 := by
            unfold Lvert
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            have hcell : ∀ t : Fin s, cellOf d0.1 ⟨aS + t.val, by omega⟩ = cellOf c'.1 ⟨aS + t.val, by omega⟩ :=
              fun t => by change (dfn _).1 = _; simp [dfn, show aS + t.val < m by omega, cellOf]
            rw [hcell i, hcell j]
          simp only [SL, SR, SQ_apply, hag1, hag2, hnh1, hnh2, and_self, ite_true, hLd0]
        · intro d _ hd
          by_cases h1 : AgreeOut aS s c.1 d.1 ∧ AgreeOut m p d.1 c'.1
          · exfalso; apply hd; apply Subtype.ext; apply Equiv.ext; intro i
            change d.1 i = dfn i
            by_cases hi : i.val < m
            · simp only [dfn, hi, ite_true]; exact h1.2 i (Or.inl hi)
            · simp only [dfn, hi, ite_false]; exact (h1.1 i (Or.inr (by omega))).symm
          · simp only [SL, SR, SQ_apply]
            split_ifs with ha hb
            · exact absurd ⟨ha.1, hb.1⟩ h1
            all_goals ring
        · simp
      · simp only [hc', and_false, ite_false]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp only [SL, SR, SQ_apply]
        split_ifs with h1 h2
        · exfalso; apply hc'
          have hPA_d : PA R_S d aS := fun i l hil hl => by
            have e := h1.1 i (Or.inl (hil ▸ hl))
            change (d.1 i).1 = _; rw [← e]; exact hc.1 i l hil hl
          have hPA_c' : PA R_S c' aS := fun i l hil hl => by
            have e := h2.1 i (Or.inl (by omega))
            change (c'.1 i).1 = _; rw [← e]; exact hPA_d i l hil hl
          have hSh_d : Sh d (aS + s) β'S := fun i => by
            by_cases hi : i.val < m
            · refine iff_of_true (by omega) ?_
              by_cases hia : i.val < aS
              · have e := h1.1 i (Or.inl hia)
                change (d.1 i).1 ∈ _; rw [← e]; exact (hc.2 i).1 (by omega)
              · have hm : cellOf d.1 i ∈ cellsIn c.1 aS s := by
                  rw [h1.1.cellsIn_eq]; exact mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩
                obtain ⟨j, hj, hji⟩ := mem_cellsIn.1 hm
                rw [← hji]; exact (hc.2 j).1 (by omega)
            · have e := h1.1 i (Or.inr (by omega))
              simpa [cellOf, e] using hc.2 i
          have hSh_c' : Sh c' (aS + s) β'S := fun i => by
            by_cases hi : i.val < m
            · have e := h2.1 i (Or.inl hi)
              simpa [cellOf, e] using hSh_d i
            · refine iff_of_false (by omega) fun hm => ?_
              have hmc : cellOf c'.1 i ∈ cellsIn d.1 m p := by
                rw [h2.1.cellsIn_eq]; exact mem_cellsIn.2 ⟨i, ⟨by omega, by have := i.2; omega⟩, rfl⟩
              obtain ⟨j, hj, hji⟩ := mem_cellsIn.1 hmc
              have := (hSh_d j).2 (hji ▸ hm); omega
          exact ⟨hPA_c', hSh_c'⟩
        all_goals ring
    · have : ¬(PA R_S c aS ∧ Sh c (aS + s) β'S ∧ PA R_S c' aS ∧ Sh c' (aS + s) β'S) :=
        fun h => hc ⟨h.1, h.2.1⟩
      simp only [this, ite_false]
      by_cases h1 : PA R_S c aS <;> by_cases h2 : Sh c (aS + s) β'S <;>
        simp [h1, h2] at hc ⊢
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hPSR_entry]
  by_cases hnh_SX : NoHoriz (S.image Prod.swap ∪ X.image Prod.swap)
  · have hcol_disj : ∀ z ∈ S, ∀ x ∈ X, x.2 ≠ z.2 :=
      (hS.union_transpose_noHoriz_iff hstrip).1 hnh_SX
    have hcross_eq : ∀ c : SYT n μ, PA R_S c aS → Sh c (aS + s) β'S →
        (∏ i : Fin s, ∏ j : Fin p,
          (1 - (cellCont (cellOf c.1 ⟨aS + s + j.val, by omega⟩) -
            cellCont (cellOf c.1 ⟨aS + i.val, by omega⟩))⁻¹)) =
        ∏ z ∈ S, horizStripFactor X z := by
      intro c hPA hSh
      obtain ⟨hcS, hcX, _⟩ := hslice_cells c hPA hSh
      have hbijS : ∏ i : Fin s, (∏ j : Fin p,
            (1 - (cellCont (cellOf c.1 ⟨aS + s + j.val, by omega⟩) -
              cellCont (cellOf c.1 ⟨aS + i.val, by omega⟩))⁻¹)) =
          ∏ z ∈ S, ∏ j : Fin p,
            (1 - (cellCont (cellOf c.1 ⟨aS + s + j.val, by omega⟩) - cellCont z.swap)⁻¹) := by
        refine Finset.prod_bij (fun i _ => (cellOf c.1 ⟨aS + i.val, by omega⟩).swap)
          (fun i _ => by
            have hm : cellOf c.1 ⟨aS + i.val, by omega⟩ ∈ S.image Prod.swap :=
              hcS ▸ mem_cellsIn.2 ⟨⟨aS + i.val, by omega⟩, ⟨by simp, by simp⟩, rfl⟩
            obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hm
            rw [← hze, Prod.swap_swap]; exact hz)
          (fun i₁ _ i₂ _ heq => by
            have := cellOf_injective c.1 (Prod.swap_injective heq)
            exact Fin.ext (by have := Fin.mk.inj this; omega))
          (fun z hz => by
            have hm : z.swap ∈ cellsIn c.1 aS s := hcS.symm ▸ Finset.mem_image_of_mem _ hz
            obtain ⟨i, hi, hiz⟩ := mem_cellsIn.1 hm
            refine ⟨⟨i.val - aS, by omega⟩, Finset.mem_univ _, ?_⟩
            have hi_eq : (⟨aS + (i.val - aS), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [hi_eq, hiz, Prod.swap_swap])
          (fun i _ => by simp)
      rw [hbijS]
      refine Finset.prod_congr rfl fun z hz => ?_
      have hcolz : ¬ ∃ x ∈ X, x.2 = z.2 := by
        rintro ⟨x, hx, hxz⟩; exact hcol_disj z hz x hx hxz
      rw [horizStripFactor, ite_eq_right_iff.2 (fun h => absurd h hcolz)]
      refine Finset.prod_bij (fun j _ => (cellOf c.1 ⟨aS + s + j.val, by omega⟩).swap)
        (fun j _ => by
          have hm : cellOf c.1 ⟨aS + s + j.val, by omega⟩ ∈ X.image Prod.swap := by
            have hidx : (⟨aS + s + j.val, by omega⟩ : Fin n) = ⟨m + j.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]
            exact hcX ▸ mem_cellsIn.2 ⟨⟨m + j.val, by omega⟩, ⟨by dsimp only [m]; omega, by dsimp only [m]; omega⟩, rfl⟩
          obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
          rw [← hxe, Prod.swap_swap]; exact hx)
        (fun j₁ _ j₂ _ heq => by
          have := cellOf_injective c.1 (Prod.swap_injective heq)
          exact Fin.ext (by have := Fin.mk.inj this; omega))
        (fun x hx => by
          have hm : x.swap ∈ cellsIn c.1 m p := hcX.symm ▸ Finset.mem_image_of_mem _ hx
          obtain ⟨j, hj, hjx⟩ := mem_cellsIn.1 hm
          refine ⟨⟨j.val - m, by omega⟩, Finset.mem_univ _, ?_⟩
          have hj_eq : (⟨aS + s + (j.val - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hj_eq, hjx, Prod.swap_swap])
        (fun j _ => by
          set x := (cellOf c.1 ⟨aS + s + j.val, by omega⟩).swap
          have hxX : x ∈ X := by
            have hm : x.swap ∈ X.image Prod.swap := by
              simp only [x, Prod.swap_swap]
              have hidx : (⟨aS + s + j.val, by omega⟩ : Fin n) = ⟨m + j.val, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx]
              exact hcX ▸ mem_cellsIn.2 ⟨⟨m + j.val, by omega⟩, ⟨by dsimp only [m]; omega, by dsimp only [m]; omega⟩, rfl⟩
            obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hm
            rwa [Prod.swap_injective hye] at hy
          have hneZ : cellContZ x ≠ cellContZ z :=
            hS.contZ_ne_of_col_unused hz hxX (fun y hy => hcol_disj z hz y hy)
          have hne : cellCont x - cellCont z ≠ 0 := sub_ne_zero.2 fun h => hneZ (by
            simp only [cellCont, cellContZ] at h ⊢; exact_mod_cast h)
          have hsw_c : ∀ u : ℕ × ℕ, cellCont u.swap = -cellCont u := fun u => by
            simp only [cellCont, Prod.swap]; ring
          have hxswap : cellOf c.1 ⟨aS + s + j.val, by omega⟩ = x.swap := by simp [x]
          rw [hxswap, hsw_c x, hsw_c z]
          have hneg : -cellCont x - -cellCont z = -(cellCont x - cellCont z) := by ring
          rw [hneg, inv_neg, sub_neg_eq_add]
          field_simp [hne])
    have hterm : ∀ c : SYT n μ,
        ∑ c' : SYT n μ,
          (if PA R_S c aS ∧ Sh c (aS + s) β'S ∧ PA R_S c' aS ∧ Sh c' (aS + s) β'S then
            Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) *
              (Lvert m p (by omega) c'.1 / (p.factorial : ℚ))
          else 0) * SLR c' c =
        (if PA R_S c aS ∧ Sh c (aS + s) β'S then
          (Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1) / ((s + p).factorial : ℚ) *
            (∏ z ∈ S, horizStripFactor X z)
        else 0) := by
      intro c
      by_cases hc : PA R_S c aS ∧ Sh c (aS + s) β'S
      · simp only [hc, true_and, ite_true]
        have hSLR_c : ∀ c' : SYT n μ, PA R_S c' aS ∧ Sh c' (aS + s) β'S →
            SLR c' c = (Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1 *
              ∏ z ∈ S, horizStripFactor X z) / ((s + p).factorial : ℚ) := by
          intro c' hc'
          have hag : AgreeOut aS (s + p) c'.1 c.1 := fun i hi => by
            have hlt : i.val < aS := by have := i.2; omega
            apply Subtype.ext; change cellOf c'.1 i = cellOf c.1 i
            exact (hc'.1 i ⟨i.val, hlt⟩ rfl hlt).trans (hc.1 i ⟨i.val, hlt⟩ rfl hlt).symm
          have hnh : NoHoriz (cellsIn c'.1 aS (s + p)) :=
            (hslice_cells c' hc'.1 hc'.2).2.2 ▸ hnh_SX
          simp only [SLR, SQ_apply, hag, hnh, and_self, ite_true]
          rw [Lvert_split aS s p (by omega) c.1, hcross_eq c hc.1 hc.2]
          have hL2 : Lvert (aS + s) p (by omega) c.1 = Lvert m p (by omega) c.1 := by
            unfold Lvert
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            have e1 : (⟨aS + s + j.val, by omega⟩ : Fin n) = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            have e2 : (⟨aS + s + i.val, by omega⟩ : Fin n) = ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [e1, e2]
          rw [hL2]
        have hsum_c' : ∑ c' : SYT n μ,
            (if PA R_S c' aS ∧ Sh c' (aS + s) β'S then
              Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) *
                (Lvert m p (by omega) c'.1 / (p.factorial : ℚ))
            else 0) * SLR c' c =
            (∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => PA R_S c' aS ∧ Sh c' (aS + s) β'S),
              Lvert aS s (by omega) c'.1 * Lvert m p (by omega) c'.1) /
              ((s.factorial : ℚ) * (p.factorial : ℚ)) *
            ((Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1 *
              ∏ z ∈ S, horizStripFactor X z) / ((s + p).factorial : ℚ)) := by
          rw [Finset.sum_div, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c' _ => ?_
          by_cases hc' : PA R_S c' aS ∧ Sh c' (aS + s) β'S
          · simp only [hc'.1, hc'.2, and_self, ite_true, hSLR_c c' hc']; ring
          · simp [hc']
        rw [hsum_c', hsum_slice,
          div_self (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s))
            (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p))), one_mul]
        ring
      · have hnot : ∀ c' : SYT n μ, ¬(PA R_S c aS ∧ Sh c (aS + s) β'S ∧ PA R_S c' aS ∧ Sh c' (aS + s) β'S) :=
          fun c' h => hc ⟨h.1, h.2.1⟩
        simp [hc, hnot]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_filter]
    have hpull : ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S),
        (Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1) / ((s + p).factorial : ℚ) *
          ∏ z ∈ S, horizStripFactor X z =
        (∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S),
          Lvert aS s (by omega) c.1 * Lvert m p (by omega) c.1) / ((s + p).factorial : ℚ) *
          ∏ z ∈ S, horizStripFactor X z := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
    rw [hpull, hsum_slice]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s p)
    rw [Nat.add_sub_cancel_left] at hch
    have hchQ : ((s + p).choose s : ℚ) * (s.factorial : ℚ) * (p.factorial : ℚ) =
        ((s + p).factorial : ℚ) := by exact_mod_cast hch
    have hfac : ((s + p).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp [hfac]
    rw [← hchQ]
  · have hLHS0 : ∑ c : SYT n μ, ∑ c' : SYT n μ,
        (if PA R_S c aS ∧ Sh c (aS + s) β'S ∧ PA R_S c' aS ∧ Sh c' (aS + s) β'S then
          Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) *
            (Lvert m p (by omega) c'.1 / (p.factorial : ℚ))
        else 0) * SLR c' c = 0 := by
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
      split_ifs with hc
      · have hnh' : ¬ NoHoriz (cellsIn c'.1 aS (s + p)) := by
          rw [(hslice_cells c' hc.2.2.1 hc.2.2.2).2.2]; exact hnh_SX
        simp [SLR, SQ_apply, hnh']
      · ring
    rw [hLHS0, mul_zero]
    have hnot_col := (hS.union_transpose_noHoriz_iff hstrip).not.1 hnh_SX
    push Not at hnot_col
    obtain ⟨z, hz, x, hx, hxz⟩ := hnot_col
    symm
    refine Finset.prod_eq_zero hz ?_
    rw [horizStripFactor, ite_eq_left_iff.2 (fun h => absurd ⟨x, hx, hxz⟩ h)]

open Classical in
/-- Helper for **Way 2**: splitting `Lvert aS s c'` across `m - j` yields `sliceWeight K S * SQ (m - j) j`. -/
private theorem Lvert_split_sliceWeight {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S K : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    (_hKS : K ⊆ S) (hKrem : IsHorizRemoval (YoungDiagram.ofPartition β) K)
    {aS s j : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p) (hKcard : K.card = j) (hjs : j ≤ s)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose)
    (δK' : Nat.Partition (n - p - j)) (hδK'_cells : (YoungDiagram.ofPartition δK').cells =
      ((YoungDiagram.ofPartition β).cells \ K).image Prod.swap)
    (Q : SYT (n - p - j) (YoungDiagram.ofPartition δK')) (hQ_PA : PA R_S Q aS)
    (c c' : SYT n (YoungDiagram.ofPartition ν.conjugate))
    (hPAQ : PA Q c (n - p - j)) (hSh : Sh c (aS + s) β'S)
    (hag : AgreeOut (n - p - j) j c.1 c'.1) :
    Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) =
      (s.choose j : ℚ)⁻¹ * (Lvert aS (s - j) (by omega) Q.1 / ((s - j).factorial : ℚ)) *
        sliceWeight K S * SQ (μ := YoungDiagram.ofPartition ν.conjugate) (n - p - j) j (by omega) c c' := by
  let m := n - p
  let rK := m - j
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  have hμ_tr : μ = νD.transpose := by simp [μ, νD, Nat.Partition.conjugate]
  have hβ'S_sub_μ : (YoungDiagram.ofPartition β'S).cells ⊆ μ.cells := by
    rw [hβ'S_eq, hμ_tr]; exact (IsHorizStrip.iff_transpose_noHoriz.1 hstrip).1
  have hslice_cells := slice_cells_of_horizStrip hp β ν hstrip S hS hsdef haS δ' hδ'_cells R_S β'S hβ'S_eq
  have hL1 : Lvert aS s (by omega) c'.1 = Lvert aS ((s - j) + j) (by omega) c'.1 := by
    have hsj : s = (s - j) + j := by omega
    unfold Lvert
    refine Fintype.prod_equiv (finCongr hsj) _ _ fun i => ?_
    refine Finset.prod_bij (fun x _ => finCongr hsj x)
      (fun x hx => Finset.mem_Ioi.2 (Fin.lt_def.2 (by have := Fin.lt_def.1 (Finset.mem_Ioi.1 hx); simpa using this)))
      (fun _ _ _ _ h => (finCongr hsj).injective h)
      (fun x hx => ⟨(finCongr hsj).symm x, Finset.mem_Ioi.2 (Fin.lt_def.2 (by
        have := Fin.lt_def.1 (Finset.mem_Ioi.1 hx); simpa using this)), by simp⟩)
      (fun x _ => by simp)
  rw [hL1, Lvert_split aS (s - j) j (by omega) c'.1]
  have hPAQ' : PA Q c' rK := fun i l hil hl => by
    have e := hag i (Or.inl (by omega))
    change (c'.1 i).1 = _; rw [← e]; exact hPAQ i l hil hl
  have hLQ : Lvert aS (s - j) (by omega) c'.1 = Lvert aS (s - j) (by omega) Q.1 := by
    unfold Lvert
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun l _ => ?_
    have hcell : ∀ t : Fin (s - j), cellOf c'.1 ⟨aS + t.val, by omega⟩ =
        cellOf Q.1 ⟨aS + t.val, by omega⟩ := fun t =>
      hPAQ' ⟨aS + t.val, by omega⟩ ⟨aS + t.val, by omega⟩ rfl (by dsimp only; omega)
    rw [hcell i, hcell l]
  have hLtail : Lvert (aS + (s - j)) j (by omega) c'.1 = Lvert (n - p - j) j (by omega) c'.1 := by
    unfold Lvert
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun l _ => ?_
    have e1 : (⟨aS + (s - j) + l.val, by omega⟩ : Fin n) = ⟨n - p - j + l.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    have e2 : (⟨aS + (s - j) + i.val, by omega⟩ : Fin n) = ⟨n - p - j + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [e1, e2]
  have hPA_RS : PA R_S c aS := fun i l hil hl =>
    (hPAQ i ⟨i.val, by omega⟩ rfl (by omega)).trans (hQ_PA ⟨i.val, by omega⟩ l hil hl)
  have hShK : Sh c rK δK' := fun i => by
    constructor
    · intro hi; rw [hPAQ i ⟨i.val, hi⟩ rfl hi]; exact (Q.1 _).2
    · intro hmem
      let l := Q.1.symm ⟨cellOf c.1 i, hmem⟩
      have h1 := hPAQ ⟨l.val, by omega⟩ l rfl l.2
      have h2 : cellOf Q.1 l = cellOf c.1 i := congrArg Subtype.val (Equiv.apply_symm_apply Q.1 _)
      have h3 := cellOf_injective c.1 (h1.trans h2)
      rw [← h3]; exact l.2
  have hcK' : cellsIn c.1 (m - j) j = K.image Prod.swap := by
    ext x; simp only [mem_cellsIn]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hm1 : cellOf c.1 i ∈ (YoungDiagram.ofPartition β'S).cells := (hSh i).1 (by omega)
      have hm2 : cellOf c.1 i ∉ (YoungDiagram.ofPartition δK').cells := fun hm => by
        have := (hShK i).2 hm; omega
      rw [hβ'S_eq] at hm1; rw [hδK'_cells] at hm2
      refine Finset.mem_image.2 ⟨(cellOf c.1 i).swap, ?_, Prod.swap_swap _⟩
      by_contra hnot
      exact hm2 (Finset.mem_image.2 ⟨(cellOf c.1 i).swap,
        Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.1 ((YoungDiagram.mem_cells _).1 hm1)), hnot⟩,
        Prod.swap_swap _⟩)
    · intro hx; obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.1 hx
      have hmβ : y.swap ∈ (YoungDiagram.ofPartition β'S).cells := by
        rw [hβ'S_eq]
        exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 ((YoungDiagram.mem_cells _).1 (hKrem.1 hyK)))
      obtain ⟨i, hi⟩ := exists_cellOf c.1 ((YoungDiagram.mem_cells _).1 (hβ'S_sub_μ hmβ))
      have him : i.val < m := by have := (hSh i).2 (hi ▸ hmβ); omega
      have hige : m - j ≤ i.val := by
        by_contra hlt; have hmδ := (hShK i).1 (by omega); rw [hi, hδK'_cells] at hmδ
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hmδ
        exact (Finset.mem_sdiff.1 hz).2 (Prod.swap_injective hze ▸ hyK)
      exact ⟨i, ⟨hige, by omega⟩, hi⟩
  have hc'K' : cellsIn c'.1 (m - j) j = K.image Prod.swap := hag.cellsIn_eq.symm.trans hcK'
  have hc'SK' : cellsIn c'.1 aS (s - j) = (S \ K).image Prod.swap := by
    have hc'S' : cellsIn c'.1 aS s = S.image Prod.swap := by
      have hagS : AgreeOut aS s c.1 c'.1 := fun i hi =>
        hag i (by rcases hi with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
      exact hagS.cellsIn_eq.symm.trans (hslice_cells c hPA_RS hSh).1
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
      have h1 : cellOf c'.1 i ∈ S.image Prod.swap :=
        hc'S' ▸ mem_cellsIn.2 ⟨i, ⟨hi.1, by omega⟩, rfl⟩
      have h2 : cellOf c'.1 i ∉ K.image Prod.swap := fun hm => by
        obtain ⟨l, hl, hli⟩ := mem_cellsIn.1 (hc'K' ▸ hm)
        have := cellOf_injective c'.1 hli; subst this; omega
      obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image.2 ⟨y, Finset.mem_sdiff.2 ⟨hyS, fun hyK => h2 (hy_eq ▸ Finset.mem_image_of_mem _ hyK)⟩, hy_eq⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hyS, hyK⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨i, hi, hiy⟩ := mem_cellsIn.1 (hc'S'.symm ▸ Finset.mem_image_of_mem _ hyS)
      refine mem_cellsIn.2 ⟨i, ⟨hi.1, ?_⟩, hiy⟩
      by_contra hge
      have hm : y.swap ∈ K.image Prod.swap :=
        hc'K' ▸ mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, hiy⟩
      obtain ⟨z, hzK, hzy⟩ := Finset.mem_image.1 hm
      exact hyK (Prod.swap_injective hzy ▸ hzK)
  have hcross : ∏ i : Fin (s - j), ∏ l : Fin j,
        (1 - (cellCont (cellOf c'.1 ⟨aS + (s - j) + l.val, by omega⟩) -
          cellCont (cellOf c'.1 ⟨aS + i.val, by omega⟩))⁻¹) =
      sliceWeight K S := by
    rw [sliceWeight]
    refine Finset.prod_bij (fun i _ => (cellOf c'.1 ⟨aS + i.val, by omega⟩).swap)
      (fun i _ => by
        have hm : cellOf c'.1 ⟨aS + i.val, by omega⟩ ∈ (S \ K).image Prod.swap :=
          hc'SK' ▸ mem_cellsIn.2 ⟨⟨aS + i.val, by omega⟩, ⟨by simp, by simp⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hm
        rw [← hye, Prod.swap_swap]; exact hy)
      (fun i₁ _ i₂ _ heq => by
        have := cellOf_injective c'.1 (Prod.swap_injective heq)
        exact Fin.ext (by have := Fin.mk.inj this; omega))
      (fun u hu => by
        obtain ⟨i, hi, hiu⟩ := mem_cellsIn.1 (hc'SK'.symm ▸ Finset.mem_image_of_mem _ hu)
        refine ⟨⟨i.val - aS, by omega⟩, Finset.mem_univ _, ?_⟩
        have hi_eq : (⟨aS + (i.val - aS), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hi_eq, hiu, Prod.swap_swap])
      (fun i _ => by
        refine Finset.prod_bij (fun l _ => (cellOf c'.1 ⟨aS + (s - j) + l.val, by omega⟩).swap)
          (fun l _ => by
            have hidx : (⟨aS + (s - j) + l.val, by omega⟩ : Fin n) = ⟨m - j + l.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hm : cellOf c'.1 ⟨aS + (s - j) + l.val, by omega⟩ ∈ K.image Prod.swap := by
              rw [hidx]; exact hc'K' ▸ mem_cellsIn.2 ⟨⟨m - j + l.val, by omega⟩, ⟨by simp, by simp⟩, rfl⟩
            obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hm
            rw [← hye, Prod.swap_swap]; exact hy)
          (fun l₁ _ l₂ _ heq => by
            have := cellOf_injective c'.1 (Prod.swap_injective heq)
            exact Fin.ext (by have := Fin.mk.inj this; omega))
          (fun v hv => by
            obtain ⟨l, hl, hlv⟩ := mem_cellsIn.1 (hc'K'.symm ▸ Finset.mem_image_of_mem _ hv)
            refine ⟨⟨l.val - (m - j), by omega⟩, Finset.mem_univ _, ?_⟩
            have hl_eq : (⟨aS + (s - j) + (l.val - (m - j)), by omega⟩ : Fin n) = l :=
              Fin.ext (by dsimp only; omega)
            rw [hl_eq, hlv, Prod.swap_swap])
          (fun l _ => by
            have hsw_c : ∀ u : ℕ × ℕ, cellCont u.swap = -cellCont u := fun u => by
              simp only [cellCont, Prod.swap]; ring
            rw [hsw_c, hsw_c]
            have hneg : -cellCont (cellOf c'.1 ⟨aS + (s - j) + l.val, by omega⟩) -
                -cellCont (cellOf c'.1 ⟨aS + i.val, by omega⟩) =
                -(cellCont (cellOf c'.1 ⟨aS + (s - j) + l.val, by omega⟩) -
                  cellCont (cellOf c'.1 ⟨aS + i.val, by omega⟩)) := by ring
            rw [hneg, inv_neg]; ring))
  have hK'_nh : NoHoriz (cellsIn c.1 (n - p - j) j) := hcK' ▸ hKrem.transpose_noHoriz
  rw [hLQ, hLtail, hcross, SQ_apply]
  simp only [hag, hK'_nh, and_self, ite_true]
  have hch := Nat.choose_mul_factorial_mul_factorial hjs
  have hchQ : (s.choose j : ℚ) * (j.factorial : ℚ) * ((s - j).factorial : ℚ) =
      (s.factorial : ℚ) := by exact_mod_cast hch
  have hf1 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hf3 : ((s - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (s - j))
  have hch_ne : (s.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjs).ne'
  field_simp [hf1, hf2, hf3, hch_ne]
  rw [← hchQ]; ring

open Classical in
/-- Helper for **Way 2**: evaluating the inner `(c, c')` sum for a fixed prefix `Q : SYT (m - j) δK'`. -/
private theorem trace_way2_innerQ {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S K : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    (hKS : K ⊆ S) (hKrem : IsHorizRemoval (YoungDiagram.ofPartition β) K)
    {aS s j : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p) (hsp : s ≤ p)
    (hKcard : K.card = j) (hjs : j ≤ s)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose)
    (hδKD : hKrem.sdiffDiagram.card = n - p - j)
    (Q : SYT (n - p - j) (YoungDiagram.ofPartition (hKrem.sdiffDiagram.toPartition hδKD).conjugate))
    (hQ_PA : PA R_S Q aS) :
    ∑ c ∈ Finset.univ.filter (fun c : SYT n (YoungDiagram.ofPartition ν.conjugate) =>
        PA Q c (n - p - j) ∧ Sh c (aS + s) β'S),
      ∑ c' ∈ Finset.univ.filter (fun c' : SYT n (YoungDiagram.ofPartition ν.conjugate) =>
        AgreeOut (n - p - j) j c.1 c'.1),
        (Lvert aS s (by omega) c'.1 / (s.factorial : ℚ)) *
          (SQ (n := n) (μ := YoungDiagram.ofPartition ν.conjugate) (n - p) p (by omega) *
            rep n (YoungDiagram.ofPartition ν.conjugate) (Cone.blockSwap (n - p - j) j)) c' c =
      (s.choose j : ℚ)⁻¹ * (Lvert aS (s - j) (by omega) Q.1 / ((s - j).factorial : ℚ)) *
        sliceWeight K S * vertSwapTraceVal hp β ν K := by
  let m := n - p
  let rK := m - j
  let μ := YoungDiagram.ofPartition ν.conjugate
  let δK' : Nat.Partition rK := (hKrem.sdiffDiagram.toPartition hδKD).conjugate
  let Aj : Matrix (SYT n μ) (SYT n μ) ℚ :=
    SQ (n := n) (μ := μ) m p (by omega) * rep n μ (Cone.blockSwap rK j)
  let β'K : Nat.Partition (rK + j) := partCast (by omega : m = rK + j) β.conjugate
  have hδK'_cells : (YoungDiagram.ofPartition δK').cells = ((YoungDiagram.ofPartition β).cells \ K).image Prod.swap := by
    simp only [δK', cells_conjugate_eq_image_swap, YoungDiagram.ofPartition_toPartition]; rfl
  have hSh_eq : ∀ c : SYT n μ, Sh c (aS + s) β'S ↔ Sh c (rK + j) β'K := fun c => by
    have hcells : (YoungDiagram.ofPartition β'K).cells = (YoungDiagram.ofPartition β'S).cells := by
      rw [hβ'S_eq]; simp [β'K, ofPartition_partCast, Nat.Partition.conjugate]
    constructor <;> intro hS' i
    · rw [hcells]; simpa [show aS + s = rK + j by omega] using hS' i
    · rw [← hcells]; simpa [show aS + s = rK + j by omega] using hS' i
  have htrQ : Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega) * Aj) =
      ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA Q c rK ∧ Sh c (aS + s) β'S),
        ∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => AgreeOut (m - j) j c.1 c'.1),
          SQ (μ := μ) (m - j) j (by omega) c c' * Aj c' c := by
    let B := Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega)
    change Matrix.trace (B * Aj) = _
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hPQS : ∀ c' : SYT n μ, B c c' =
        if PA Q c rK ∧ Sh c (aS + s) β'S then SQ (μ := μ) (m - j) j (by omega) c c' else 0 := by
      intro c'
      simp only [B]
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dRQ, ← hSh_eq c]
        by_cases h1 : PA Q c (n - p - j) <;> by_cases h2 : Sh c (aS + s) β'S <;> simp [h1, h2, rK, m]
      · intro d _ hd; simp [Pj, PrQ, Matrix.diagonal_apply_ne _ hd.symm]
      · simp
    simp_rw [hPQS]
    by_cases hc : PA Q c rK ∧ Sh c (aS + s) β'S
    · simp only [hc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c' _ => ?_
      by_cases hag : AgreeOut (m - j) j c.1 c'.1
      · simp [hag]
      · simp [hag, SQ_eq_zero_of_not_agreeOut (m - j) j (by omega) hag]
    · simp [hc]
  have hsum_cc' : ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA Q c rK ∧ Sh c (aS + s) β'S),
      ∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => AgreeOut (m - j) j c.1 c'.1),
        (Lvert aS s (by omega) c'.1 / (s.factorial : ℚ)) * Aj c' c =
      ((s.choose j : ℚ)⁻¹ * (Lvert aS (s - j) (by omega) Q.1 / ((s - j).factorial : ℚ)) *
        sliceWeight K S) *
      Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega) * Aj) := by
    rw [htrQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hch := (Finset.mem_filter.1 hc).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [Lvert_split_sliceWeight hp β ν hstrip S K hS hKS hKrem hsdef haS hKcard hjs δ' hδ'_cells R_S β'S hβ'S_eq
      δK' hδK'_cells Q hQ_PA c c' hch.1 hch.2 (Finset.mem_filter.1 hc').2]
    ring
  change ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA Q c rK ∧ Sh c (aS + s) β'S),
      ∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => AgreeOut (m - j) j c.1 c'.1),
        (Lvert aS s (by omega) c'.1 / (s.factorial : ℚ)) * Aj c' c = _
  rw [hsum_cc']
  congr 1
  have htr_absorb : Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega) * Aj) =
      Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (rK + j) p (by omega) *
        rep n μ (Cone.blockSwap rK j)) := by
    have hcommQ : Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega) =
        SQ (n := n) (m - j) j (by omega) * Pj (μ := μ) (dRQ Q) β'K := by
      have h1 := Pj_comm_SQ_left (n := n) (μ := μ) (a := rK) (s := j) (by omega) Q β'K
      simpa [rK] using h1
    have habs := SQ_mul_blockSwap_mul_SQ (n := n) (m := m) (p := p) (j := j) (μ := μ)
      (by omega) (by omega) (hjs.trans hsp)
    calc Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (m - j) j (by omega) * Aj)
        = Matrix.trace (SQ (n := n) (m - j) j (by omega) * (Pj (μ := μ) (dRQ Q) β'K * Aj)) := by
          rw [hcommQ, Matrix.mul_assoc]
      _ = Matrix.trace ((Pj (μ := μ) (dRQ Q) β'K * Aj) * SQ (n := n) (m - j) j (by omega)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * (Aj * SQ (n := n) (m - j) j (by omega))) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * Aj) := by rw [habs]
      _ = Matrix.trace (Pj (μ := μ) (dRQ Q) β'K * SQ (n := n) (rK + j) p (by omega) *
            rep n μ (Cone.blockSwap rK j)) := by
          simp only [Aj, Matrix.mul_assoc]
          have hm_eq : m = rK + j := by dsimp only [rK, m]; omega
          have hsq : SQ (n := n) (μ := μ) m p (by omega) = SQ (n := n) (μ := μ) (rK + j) p (by omega) := by
            congr 1
          rw [hsq]
  rw [htr_absorb, trace_col_indep_prefix (by omega) β'K Q ⟨tabCell δK', isStd_tabCell δK'⟩]
  have hrKj : rK + j = n - p := by simp only [rK, m]; omega
  have hsq : SQ (n := n) (μ := μ) (rK + j) p (by omega) = SQ (n := n) (μ := μ) (n - p) p (by omega) := by
    congr 1
  rw [hsq]
  simp only [vertSwapTraceVal, hKrem, dite_true]
  subst hKcard
  rfl

open Classical in
/-- **Way 2** single crossing term: for `j ≤ s ≤ p`,
`Tr(P * SL * SR * W_j * SL * SR) = C(s, j)⁻¹ * ∑_{K ∈ powersetCard j S} sliceWeight K S * vertSwapTraceVal K`. -/
private theorem trace_way2_markedSwap_term {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (ν : Nat.Partition n)
    (hstrip : IsHorizStrip (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p)
    (S : Finset (ℕ × ℕ)) (hS : IsHorizRemoval (YoungDiagram.ofPartition β) S)
    {aS s : ℕ} (hsdef : s = S.card) (haS : aS + s = n - p) (hsp : s ≤ p)
    (δ' : Nat.Partition aS) (hδ'_cells : (YoungDiagram.ofPartition δ').cells =
      ((YoungDiagram.ofPartition β).cells \ S).image Prod.swap)
    (R_S : SYT aS (YoungDiagram.ofPartition δ'))
    (β'S : Nat.Partition (aS + s)) (hβ'S_eq : YoungDiagram.ofPartition β'S = (YoungDiagram.ofPartition β).transpose)
    (j : ℕ) (hjs : j ≤ s) :
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν.conjugate) (dRQ R_S) β'S *
        SQ (n := n) aS s (by omega) * SQ (n := n) (n - p) p (by omega) *
        rep n (YoungDiagram.ofPartition ν.conjugate) (Cone.blockSwap (n - p - j) j) *
        SQ (n := n) aS s (by omega) * SQ (n := n) (n - p) p (by omega)) =
      (s.choose j : ℚ)⁻¹ * ∑ K ∈ S.powersetCard j, sliceWeight K S * vertSwapTraceVal hp β ν K := by
  let m := n - p
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  let P : Matrix (SYT n μ) (SYT n μ) ℚ := Pj (μ := μ) (dRQ R_S) β'S
  let SL : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) aS s (by omega)
  let SR : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) m p (by omega)
  let Aj : Matrix (SYT n μ) (SYT n μ) ℚ := SR * rep n μ (Cone.blockSwap (m - j) j)
  have hμ_tr : μ = νD.transpose := by simp [μ, νD, Nat.Partition.conjugate]
  have hβ'S_sub_μ : (YoungDiagram.ofPartition β'S).cells ⊆ μ.cells := by
    rw [hβ'S_eq, hμ_tr]; exact (IsHorizStrip.iff_transpose_noHoriz.1 hstrip).1
  have hS'_nh : NoHoriz (S.image Prod.swap) := hS.transpose_noHoriz
  have hS'_eq : (YoungDiagram.ofPartition β'S).cells \ (YoungDiagram.ofPartition δ').cells =
      S.image Prod.swap := by
    rw [hδ'_cells, hβ'S_eq]
    ext ⟨i, j'⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Finset.mem_image, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(j', i), ?_, rfl, rfl⟩
      by_contra hnot
      exact h2 ⟨(j', i), ⟨(YoungDiagram.mem_cells _).2 h1, hnot⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, hSmem, rfl, rfl⟩
      refine ⟨(YoungDiagram.mem_cells _).1 (hS.1 hSmem), ?_⟩
      rintro ⟨⟨u', v'⟩, ⟨_, hnot⟩, h1, h2⟩
      subst h1; subst h2; exact hnot hSmem
  have hSL_sq : SL * SL = SL := SQ_mul_self (by omega)
  have hSR_sq : SR * SR = SR := SQ_mul_self (by omega)
  have hP_SL : P * SL = SL * P := Pj_comm_SQ_left (by omega) R_S β'S
  have hP_SR : P * SR = SR * P := by
    have h1 := Pj_comm_SQ_right (n := n) (μ := μ) (a := aS) (s := s) (p := p) (by omega) R_S β'S
    have hsq_eq : SQ (n := n) (μ := μ) (aS + s) p (by omega) = SR := by
      simp only [SR]; congr 1
    rwa [hsq_eq] at h1
  have hSL_SR : SL * SR = SR * SL := by
    refine SQ_comm (n := n) (p := m) (L := p) (by omega) SL fun i hi => ?_
    symm
    refine SQ_comm (n := n) (p := aS) (L := s) (by omega) _ fun l hl => ?_
    exact M_comm_far (n := n) (by omega) (by omega) (Or.inr (by omega))
  have hslice_cells := slice_cells_of_horizStrip hp β ν hstrip S hS hsdef haS δ' hδ'_cells R_S β'S hβ'S_eq
  change Matrix.trace (P * SL * SR * rep n μ (Cone.blockSwap (m - j) j) * SL * SR) = _
  have htr_red : Matrix.trace (P * SL * SR * rep n μ (Cone.blockSwap (m - j) j) * SL * SR) =
      Matrix.trace ((P * SL) * Aj) := by
    have h1 : Matrix.trace (P * SL * SR * rep n μ (Cone.blockSwap (m - j) j) * SL * SR) =
        Matrix.trace ((SL * SR) * (P * SL) * Aj) := by
      calc Matrix.trace (P * SL * SR * rep n μ (Cone.blockSwap (m - j) j) * SL * SR)
          = Matrix.trace ((P * SL * Aj) * (SL * SR)) := by simp only [Aj, Matrix.mul_assoc]
        _ = Matrix.trace ((SL * SR) * (P * SL * Aj)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((SL * SR) * (P * SL) * Aj) := by simp only [Matrix.mul_assoc]
    have h2 : (SL * SR) * (P * SL) * Aj = (P * SL) * Aj := by
      have hSR_Aj : SR * Aj = Aj := by
        simp only [Aj, ← Matrix.mul_assoc, hSR_sq]
      calc (SL * SR) * (P * SL) * Aj
          = SL * (SR * P) * SL * Aj := by simp only [Matrix.mul_assoc]
        _ = (SL * P) * (SR * SL) * Aj := by rw [← hP_SR]; simp only [Matrix.mul_assoc]
        _ = P * (SL * SL) * (SR * Aj) := by rw [← hP_SL, ← hSL_SR]; simp only [Matrix.mul_assoc]
        _ = P * SL * Aj := by rw [hSL_sq, hSR_Aj]
    rw [h1, h2]
  rw [htr_red]
  have htr_expand : Matrix.trace ((P * SL) * Aj) =
      ∑ c ∈ Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S),
        ∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => AgreeOut (m - j) j c.1 c'.1),
          (Lvert aS s (by omega) c'.1 / (s.factorial : ℚ)) * Aj c' c := by
    let B := P * SL
    change Matrix.trace (B * Aj) = _
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hPSL : ∀ c' : SYT n μ, B c c' =
        if PA R_S c aS ∧ Sh c (aS + s) β'S then
          if AgreeOut aS s c.1 c'.1 then Lvert aS s (by omega) c'.1 / (s.factorial : ℚ) else 0
        else 0 := by
      intro c'
      simp only [B]
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp only [P, Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dRQ]
        by_cases hc : PA R_S c aS ∧ Sh c (aS + s) β'S
        · simp only [hc.1, hc.2, and_self, ite_true, one_mul, SL, SQ_apply,
            (hslice_cells c hc.1 hc.2).1, hS'_nh, and_true]
        · have h0 : (if PA R_S c aS then (1 : ℚ) else 0) * (if Sh c (aS + s) β'S then 1 else 0) = 0 := by
            by_cases h1 : PA R_S c aS <;> by_cases h2 : Sh c (aS + s) β'S <;> simp [h1, h2] at hc ⊢
          rw [h0, zero_mul]
          exact (ite_eq_right_iff.2 fun h => absurd h hc).symm
      · intro d _ hd; simp [P, Pj, PrQ, Matrix.diagonal_apply_ne _ hd.symm]
      · simp
    simp_rw [hPSL]
    by_cases hc : PA R_S c aS ∧ Sh c (aS + s) β'S
    · simp only [hc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c' _ => ?_
      by_cases hag : AgreeOut (m - j) j c.1 c'.1
      · have hagS : AgreeOut aS s c.1 c'.1 := fun i hi =>
          hag i (by rcases hi with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
        simp [hag, hagS]
      · simp only [hag, ite_false]
        by_cases hagS : AgreeOut aS s c.1 c'.1
        · have hne : ¬ ∀ i : Fin n, i.val < m - j → c'.1 i = c.1 i := fun hpre => hag fun i hi => by
            rcases hi with h1 | h2
            · exact (hpre i h1).symm
            · exact hagS i (Or.inr (by omega))
          have hAj0 : Aj c' c = 0 :=
            SQ_mul_blockSwap_eq_zero_of_ne_prefix (m := m) (p := p) (j := j) (by omega) (by omega) hne
          rw [hAj0, mul_zero]
        · simp [hagS]
    · simp [hc]
  rw [htr_expand]
  let Kof : SYT n μ → Finset (ℕ × ℕ) := fun c => (cellsIn c.1 (m - j) j).image Prod.swap
  have hKof_mem : ∀ c ∈ Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S),
      Kof c ∈ S.powersetCard j := by
    intro c hc
    have hch := (Finset.mem_filter.1 hc).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hy
      have hmemS' : cellOf c.1 i ∈ S.image Prod.swap :=
        (hslice_cells c hch.1 hch.2).1 ▸ mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩
      obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hmemS'
      rw [← hze, Prod.swap_swap]; exact hz
    · dsimp only [Kof]
      rw [Finset.card_image_of_injective _ Prod.swap_injective, cellsIn,
        Finset.card_image_of_injective _ (cellOf_injective c.1)]
      have hf : (Finset.univ.filter fun i : Fin n => m - j ≤ i.val ∧ i.val < m - j + j) =
          (Finset.Ico (m - j) (m - j + j)).attachFin (fun x hx => by have := (Finset.mem_Ico.1 hx).2; omega) := by
        ext i; simp [Finset.mem_Ico]
      rw [hf, Finset.card_attachFin, Nat.card_Ico]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hKof_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKS : K ⊆ S := (Finset.mem_powersetCard.1 hK).1
  have hKcard : K.card = j := (Finset.mem_powersetCard.1 hK).2
  by_cases hKrem : IsHorizRemoval βD K
  · let rK := m - j
    have hδKD : hKrem.sdiffDiagram.card = rK := by
      simp only [IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hKrem.1,
        βD, YoungDiagram.card_ofPartition, rK, m, hKcard]
    let δK' : Nat.Partition rK := (hKrem.sdiffDiagram.toPartition hδKD).conjugate
    have hδK'_cells : (YoungDiagram.ofPartition δK').cells = (βD.cells \ K).image Prod.swap := by
      simp only [δK', cells_conjugate_eq_image_swap, YoungDiagram.ofPartition_toPartition]; rfl
    have hδ'_sub_δK' : (YoungDiagram.ofPartition δ').cells ⊆ (YoungDiagram.ofPartition δK').cells := by
      rw [hδ'_cells, hδK'_cells]
      exact Finset.image_subset_image (Finset.sdiff_subset_sdiff subset_rfl hKS)
    have hδK'_sub_β'S : (YoungDiagram.ofPartition δK').cells ⊆ (YoungDiagram.ofPartition β'S).cells := by
      rw [hδK'_cells, hβ'S_eq]
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy).1))
    have hSh_δK' : ∀ c : SYT n μ, PA R_S c aS → Sh c (aS + s) β'S → Kof c = K → Sh c rK δK' := by
      intro c _ hSh hKeq i
      have hK'_eq : cellsIn c.1 (m - j) j = K.image Prod.swap := by
        rw [← hKeq]; dsimp only [Kof]; rw [Finset.image_image]; simp
      have hcells_diff : (YoungDiagram.ofPartition δK').cells =
          (YoungDiagram.ofPartition β'S).cells \ K.image Prod.swap := by
        rw [hδK'_cells, hβ'S_eq]
        ext ⟨u, v⟩
        simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          Finset.mem_image, Prod.swap, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a1, b1⟩, ⟨h1, h2⟩, rfl, rfl⟩
          exact ⟨(YoungDiagram.mem_cells _).1 h1, fun ⟨⟨a2, b2⟩, h2', e1, e2⟩ => by
            subst e1; subst e2; exact h2 h2'⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(v, u), ⟨(YoungDiagram.mem_cells _).2 h1, fun hK' => h2 ⟨(v, u), hK', rfl, rfl⟩⟩, rfl, rfl⟩
      rw [hcells_diff, ← hK'_eq]
      constructor
      · intro hi
        refine Finset.mem_sdiff.2 ⟨(hSh i).1 (by omega), fun hm => ?_⟩
        obtain ⟨l, hl, hli⟩ := mem_cellsIn.1 hm
        have := cellOf_injective c.1 hli; subst this; omega
      · intro hmem
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hmem
        have him : i.val < m := by have := (hSh i).2 h1; omega
        by_contra hge
        exact h2 (mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩)
    let fibQ : Finset (SYT rK (YoungDiagram.ofPartition δK')) :=
      Finset.univ.filter fun Q => PA R_S Q aS
    let toQ : SYT n μ → Option (SYT rK (YoungDiagram.ofPartition δK')) := fun c =>
      if hc : Sh c rK δK' then some (restrictSYT (by omega : rK ≤ n) c hc).1 else none
    have hmapsQ : ∀ c ∈ (Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S)).filter
        (fun c => Kof c = K), toQ c ∈ fibQ.image some := by
      intro c hc
      obtain ⟨h1, hKeq⟩ := Finset.mem_filter.1 hc
      have hch := (Finset.mem_filter.1 h1).2
      have hShK := hSh_δK' c hch.1 hch.2 hKeq
      refine Finset.mem_image.2 ⟨(restrictSYT (by omega : rK ≤ n) c hShK).1, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i l hil hl => ?_⟩
        have hPA_Q := (restrictSYT (by omega : rK ≤ n) c hShK).2
        exact (hPA_Q ⟨i.val, by omega⟩ i rfl i.2).symm.trans (hch.1 ⟨i.val, by omega⟩ l hil hl)
      · simp [toQ, hShK]
    rw [← Finset.sum_fiberwise_of_maps_to hmapsQ,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hinnerQ : ∀ Q ∈ fibQ,
        ∑ c ∈ ((Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S)).filter
          (fun c => Kof c = K)).filter (fun c => toQ c = some Q),
          ∑ c' ∈ Finset.univ.filter (fun c' : SYT n μ => AgreeOut (m - j) j c.1 c'.1),
            (Lvert aS s (by omega) c'.1 / (s.factorial : ℚ)) * Aj c' c =
        (s.choose j : ℚ)⁻¹ * (Lvert aS (s - j) (by omega) Q.1 / ((s - j).factorial : ℚ)) *
          sliceWeight K S * vertSwapTraceVal hp β ν K := by
      intro Q hQ
      have hQ_PA : PA R_S Q aS := (Finset.mem_filter.1 hQ).2
      have hfiltQ : ((Finset.univ.filter (fun c : SYT n μ => PA R_S c aS ∧ Sh c (aS + s) β'S)).filter
          (fun c => Kof c = K)).filter (fun c => toQ c = some Q) =
          Finset.univ.filter (fun c : SYT n μ => PA Q c rK ∧ Sh c (aS + s) β'S) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨hPA, hSh⟩, hKeq⟩, hto⟩
          have hShK := hSh_δK' c hPA hSh hKeq
          simp only [toQ, hShK, dite_true, Option.some.injEq] at hto
          have hPA_Q := (restrictSYT (by omega : rK ≤ n) c hShK).2
          rw [hto] at hPA_Q
          exact ⟨hPA_Q, hSh⟩
        · rintro ⟨hPAQ, hSh⟩
          have hPA_RS : PA R_S c aS := fun i l hil hl =>
            (hPAQ i ⟨i.val, by omega⟩ rfl (by omega)).trans (hQ_PA ⟨i.val, by omega⟩ l hil hl)
          have hShK : Sh c rK δK' := fun i => by
            constructor
            · intro hi; rw [hPAQ i ⟨i.val, hi⟩ rfl hi]; exact (Q.1 _).2
            · intro hmem
              let l := Q.1.symm ⟨cellOf c.1 i, hmem⟩
              have h1 := hPAQ ⟨l.val, by omega⟩ l rfl l.2
              have h2 : cellOf Q.1 l = cellOf c.1 i := congrArg Subtype.val (Equiv.apply_symm_apply Q.1 _)
              have h3 := cellOf_injective c.1 (h1.trans h2)
              rw [← h3]; exact l.2
          have hKeq : Kof c = K := by
            have hcells_K' : cellsIn c.1 (m - j) j = K.image Prod.swap := by
              ext x; simp only [mem_cellsIn]
              constructor
              · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
                have hm1 : cellOf c.1 i ∈ (YoungDiagram.ofPartition β'S).cells := (hSh i).1 (by omega)
                have hm2 : cellOf c.1 i ∉ (YoungDiagram.ofPartition δK').cells := fun hm => by
                  have := (hShK i).2 hm; omega
                rw [hβ'S_eq] at hm1; rw [hδK'_cells] at hm2
                have hm1' := YoungDiagram.mem_transpose.1 ((YoungDiagram.mem_cells _).1 hm1)
                refine Finset.mem_image.2 ⟨(cellOf c.1 i).swap, ?_, Prod.swap_swap _⟩
                by_contra hnot
                exact hm2 (Finset.mem_image.2 ⟨(cellOf c.1 i).swap,
                  Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hm1', hnot⟩, Prod.swap_swap _⟩)
              · intro hx
                obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.1 hx
                have hmβ : y.swap ∈ (YoungDiagram.ofPartition β'S).cells := by
                  rw [hβ'S_eq]
                  exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2 ((YoungDiagram.mem_cells _).1 (hKrem.1 hyK)))
                obtain ⟨i, hi⟩ := exists_cellOf c.1 ((YoungDiagram.mem_cells _).1 (hβ'S_sub_μ hmβ))
                have him : i.val < m := by have := (hSh i).2 (hi ▸ hmβ); omega
                have hige : m - j ≤ i.val := by
                  by_contra hlt
                  have hmδ := (hShK i).1 (by omega)
                  rw [hi, hδK'_cells] at hmδ
                  obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hmδ
                  exact (Finset.mem_sdiff.1 hz).2 (Prod.swap_injective hze ▸ hyK)
                exact ⟨i, ⟨hige, by omega⟩, hi⟩
            dsimp only [Kof]; rw [hcells_K', Finset.image_image]; simp
          refine ⟨⟨⟨hPA_RS, hSh⟩, hKeq⟩, ?_⟩
          simp only [toQ, hShK, dite_true, Option.some.injEq]
          apply Subtype.ext; apply Equiv.ext; intro l; apply Subtype.ext
          exact hPAQ ⟨l.val, by omega⟩ l rfl l.2
      rw [hfiltQ]
      exact trace_way2_innerQ hp β ν hstrip S K hS hKS hKrem hsdef haS hsp hKcard hjs
        δ' hδ'_cells R_S β'S hβ'S_eq hδKD Q hQ_PA
    rw [Finset.sum_congr rfl hinnerQ]
    have hpullQ : ∑ Q ∈ fibQ,
        (s.choose j : ℚ)⁻¹ * (Lvert aS (s - j) (by omega) Q.1 / ((s - j).factorial : ℚ)) *
          sliceWeight K S * vertSwapTraceVal hp β ν K =
        (s.choose j : ℚ)⁻¹ * sliceWeight K S * vertSwapTraceVal hp β ν K *
          ((∑ Q ∈ fibQ, Lvert aS (s - j) (by omega) Q.1) / ((s - j).factorial : ℚ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by ring
    rw [hpullQ]
    have hQ0 := extendSYT (by omega : aS ≤ rK) (YoungDiagram.card_ofPartition δ')
      (YoungDiagram.card_ofPartition δK') hδ'_sub_δK' R_S
    have hfibQ_eq : fibQ = Finset.univ.filter (fun Q : SYT rK (YoungDiagram.ofPartition δK') =>
        AgreeOut aS (s - j) Q.1 hQ0.1.1) := by
      ext Q; simp only [fibQ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hPA i hi
        have hlt : i.val < aS := by have := i.2; omega
        apply Subtype.ext; change cellOf Q.1 i = cellOf hQ0.1.1 i
        exact (hPA i ⟨i.val, hlt⟩ rfl hlt).trans (hQ0.2 i ⟨i.val, hlt⟩ rfl hlt).symm
      · intro hag i l hil hl
        have e := hag i (Or.inl (hil ▸ hl))
        change (Q.1 i).1 = _; rw [e]; exact hQ0.2 i l hil hl
    have hQ0_nh : NoHoriz (cellsIn hQ0.1.1 aS (s - j)) := by
      have hsub : cellsIn hQ0.1.1 aS (s - j) ⊆ S.image Prod.swap := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
        have hm1 : cellOf hQ0.1.1 i ∈ (YoungDiagram.ofPartition β'S).cells :=
          hδK'_sub_β'S (hQ0.1.1 i).2
        have hm2 : cellOf hQ0.1.1 i ∉ (YoungDiagram.ofPartition δ').cells := fun hmem => by
          let l := R_S.1.symm ⟨cellOf hQ0.1.1 i, hmem⟩
          have h1 := hQ0.2 ⟨l.val, by omega⟩ l rfl l.2
          have h2 : cellOf R_S.1 l = cellOf hQ0.1.1 i := congrArg Subtype.val (Equiv.apply_symm_apply R_S.1 _)
          have h3 := cellOf_injective hQ0.1.1 (h1.trans h2)
          have hval := congrArg Fin.val h3
          have hl2 := l.2; have hi1 := hi.1
          dsimp only at hval; omega
        rw [← hS'_eq]; exact Finset.mem_sdiff.2 ⟨hm1, hm2⟩
      exact fun x hx hx' => hS'_nh x (hsub hx) (hsub hx')
    rw [hfibQ_eq, sum_Lvert_fibre (by omega) hQ0.1 hQ0_nh,
      div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (s - j))), mul_one]
    ring
  · rw [sliceWeight_eq_zero_of_not_horizRemoval hS hKS hKrem, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun c hc => ?_
    exfalso
    obtain ⟨hc1, hKeq⟩ := Finset.mem_filter.1 hc
    have hch := (Finset.mem_filter.1 hc1).2
    apply hKrem
    refine ⟨hKS.trans hS.1, fun x hx => hS.2.1 x (hKS hx), fun x hx hright => ?_⟩
    by_contra hnotK
    have hxr : (x.1, x.2 + 1) ∈ S := hS.2.2 x (hKS hx) hright
    have hxK' : x.swap ∈ cellsIn c.1 (m - j) j := by
      rw [← hKeq] at hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
      rwa [← hyx, Prod.swap_swap]
    obtain ⟨ix, hix, hix_eq⟩ := mem_cellsIn.1 hxK'
    have hrS' : (x.1, x.2 + 1).swap ∈ cellsIn c.1 aS s :=
      (hslice_cells c hch.1 hch.2).1.symm ▸ Finset.mem_image_of_mem _ hxr
    obtain ⟨ir, hir, hir_eq⟩ := mem_cellsIn.1 hrS'
    have hle : cellOf c.1 ix ≤ cellOf c.1 ir := by
      rw [hix_eq, hir_eq]; exact ⟨Nat.le_succ _, le_rfl⟩
    have hix_le_ir := Fin.le_def.1 (c.2 ix ir hle)
    have hmemK' : (x.1, x.2 + 1).swap ∈ cellsIn c.1 (m - j) j :=
      mem_cellsIn.2 ⟨ir, ⟨by omega, by omega⟩, hir_eq⟩
    exact hnotK (hKeq ▸ Finset.mem_image.2 ⟨(x.1, x.2 + 1).swap, hmemK', Prod.swap_swap _⟩)

open Classical in
/-- **Way 1 + Way 2 trace formula**: the seminormal trace of the vertical marked swap equals
`(-1)^|J| * markedSwapScalar β ν J p` for every `ν : Nat.Partition n`. -/
private theorem trace_vertSwap_eq_markedSwapScalar {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (ν : Nat.Partition n) :
    let m := n - p
    let k := J.card
    let a := m - k
    let γD := hJ.sdiffDiagram
    have hγD : γD.card = a := by
      simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
        YoungDiagram.card_ofPartition, a, m, k]
    let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
    let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
    have hkm : k ≤ m := by
      have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
      rw [YoungDiagram.card_ofPartition] at h1; exact h1
    let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν.conjugate) (dRQ R') β' *
        SQ m p (by omega) * rep n (YoungDiagram.ofPartition ν.conjugate) (Cone.blockSwap a k)) =
      (-1 : ℚ) ^ k * markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p := by
  intro m k a γD hγD γ' R' hkm β'
  let βD := YoungDiagram.ofPartition β
  let νD := YoungDiagram.ofPartition ν
  let μ := YoungDiagram.ofPartition ν.conjugate
  have hμ_tr : μ = νD.transpose := by simp [μ, νD, Nat.Partition.conjugate]
  have hβ'_tr : YoungDiagram.ofPartition β' = βD.transpose := by
    simp [β', ofPartition_partCast, βD, Nat.Partition.conjugate]
  -- Case 1: `ν / β` is NOT a horizontal `p`-strip — both sides are `0`
  by_cases hstrip : IsHorizStrip βD νD p
  swap
  · rw [markedSwapScalar, ite_eq_right_iff.2 (fun h => absurd h.1 hstrip), mul_zero]
    have hzero : Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega) = 0 := by
      ext c c'
      simp only [Matrix.mul_apply, Matrix.zero_apply, Pj, PrQ, Matrix.diagonal_mul_diagonal]
      rw [Finset.sum_eq_single c]
      · simp only [Matrix.diagonal_apply_eq]
        by_cases hsh : Sh c (a + k) β'
        · simp only [hsh, ite_true, mul_one]
          rw [SQ_apply]
          split_ifs with hcond
          · exfalso
            apply hstrip
            rw [IsHorizStrip.iff_transpose_noHoriz]
            have hsub : βD.transpose.cells ⊆ νD.transpose.cells := by
              rw [← hβ'_tr, ← hμ_tr]
              intro x hx
              have hcells := sh_cells (n := n) (μ := μ) (by omega : a + k ≤ n) hsh
              rw [hcells] at hx
              obtain ⟨i, _, rfl⟩ := (mem_prefixDiagram_iff c (a + k) x).1 hx
              exact (YoungDiagram.mem_cells _).2 (cellOf_mem c.1 i)
            have hcells_eq : cellsIn c.1 m p = νD.transpose.cells \ βD.transpose.cells := by
              rw [← hβ'_tr, ← hμ_tr]
              ext x
              simp only [mem_cellsIn, Finset.mem_sdiff]
              constructor
              · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
                refine ⟨(YoungDiagram.mem_cells _).2 (cellOf_mem c.1 i), fun hmem => ?_⟩
                have := (hsh i).2 hmem; omega
              · rintro ⟨hxμ, hxβ⟩
                obtain ⟨i, hi⟩ := exists_cellOf c.1 ((YoungDiagram.mem_cells _).1 hxμ)
                refine ⟨i, ⟨?_, by have := i.2; omega⟩, hi⟩
                by_contra hlt
                exact hxβ (hi ▸ (hsh i).1 (by omega))
            have hcard : (νD.transpose.cells \ βD.transpose.cells).card = p := by
              rw [Finset.card_sdiff_of_subset hsub]
              have c1 : νD.transpose.cells.card = n := by
                rw [← hμ_tr]; exact YoungDiagram.card_ofPartition ν.conjugate
              have c2 : βD.transpose.cells.card = m := by
                rw [← hβ'_tr]; exact (YoungDiagram.card_ofPartition β').trans (by omega)
              omega
            exact ⟨hsub, hcard, hcells_eq ▸ hcond.2⟩
          · ring
        · simp [hsh]
      · intro d _ hd; simp [Matrix.diagonal_apply_ne _ hd.symm]
      · simp
    rw [hzero, Matrix.zero_mul, Matrix.trace_zero]
  -- Case 2: `ν / β` IS a horizontal `p`-strip!
  let X := νD.cells \ βD.cells
  let gVal : Finset (ℕ × ℕ) → ℚ := fun S =>
    (-1 : ℚ) ^ S.card * (p.choose S.card : ℚ) * vertSwapTraceVal hp β ν S
  have hrec : ∀ S ∈ J.powerset, IsHorizRemoval βD S →
      ∏ z ∈ S, horizStripFactor X z = ∑ K ∈ S.powerset, sliceWeight K S * gVal K := by
    intro S hSJ hS
    have hSsubJ : S ⊆ J := Finset.mem_powerset.1 hSJ
    let s := S.card
    have hsp : s ≤ p := (Finset.card_le_card hSsubJ).trans hJp
    have hsm : s ≤ m := by
      have h1 : S.card ≤ βD.card := Finset.card_le_card hS.1
      rw [YoungDiagram.card_ofPartition] at h1; exact h1
    let aS := m - s
    have haS_add : aS + s = m := by omega
    have hδD : hS.sdiffDiagram.card = aS := by
      simp only [IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hS.1,
        βD, YoungDiagram.card_ofPartition, aS, m, s]
    let δ' : Nat.Partition aS := (hS.sdiffDiagram.toPartition hδD).conjugate
    let R_S : SYT aS (YoungDiagram.ofPartition δ') := ⟨tabCell δ', isStd_tabCell δ'⟩
    let β'S : Nat.Partition (aS + s) := partCast (by omega : m = aS + s) β.conjugate
    have hδ'_cells : (YoungDiagram.ofPartition δ').cells = (βD.cells \ S).image Prod.swap := by
      simp only [δ', cells_conjugate_eq_image_swap, YoungDiagram.ofPartition_toPartition]; rfl
    have hβ'S_eq : YoungDiagram.ofPartition β'S = βD.transpose := by
      simp [β'S, ofPartition_partCast, βD, Nat.Partition.conjugate]
    let P : Matrix (SYT n μ) (SYT n μ) ℚ := Pj (μ := μ) (dRQ R_S) β'S
    let SL : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) aS s (by omega)
    let SR : Matrix (SYT n μ) (SYT n μ) ℚ := SQ (μ := μ) m p (by omega)
    have hway1 := trace_way1_markedSwap hp β ν hstrip S hS rfl haS_add δ' hδ'_cells R_S β'S hβ'S_eq
    have hdc := congrArg Matrix.trace (SQ_doubleCoset (n := n) (a := aS) (k := s) (p := p) (μ := μ)
      (by omega) hsp |> congrArg (P * ·))
    simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul] at hdc
    have hSL_eq : SQ (μ := μ) (aS + s) p (by omega) = SR := by simp only [SR]; congr 1
    simp only [← Matrix.mul_assoc, hSL_eq] at hdc
    rw [hway1] at hdc
    have hsum_j : ∑ j ∈ Finset.range (s + 1),
        ((-1 : ℚ) ^ j * (s.choose j : ℚ) * (p.choose j : ℚ)) *
          Matrix.trace (P * SL * SR * rep n μ (Cone.blockSwap (aS + s - j) j) * SL * SR) =
        ∑ K ∈ S.powerset, sliceWeight K S * gVal K := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s + 1))
        (fun K hK => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hK))))]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hfilt : S.powerset.filter (fun K => K.card = j) = S.powersetCard j := by
        ext K; simp [Finset.mem_powersetCard]
      rw [hfilt, show aS + s - j = m - j by omega,
        trace_way2_markedSwap_term hp β ν hstrip S hS rfl haS_add hsp δ' hδ'_cells R_S β'S hβ'S_eq j hjs]
      have hch_ne : (s.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjs).ne'
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hKc : K.card = j := (Finset.mem_powersetCard.1 hK).2
      have hsc : (S.card.choose j : ℚ) = (s.choose j : ℚ) := rfl
      simp only [gVal, hKc, hsc]
      field_simp [hch_ne]
    exact hdc.trans hsum_j
  have hinv : ∑ K ∈ J.powerset, (-1 : ℚ) ^ (J.card - K.card) * sliceWeight K J *
      ∏ z ∈ K, horizStripFactor X z = gVal J := by
    have hstep : ∀ K ∈ J.powerset,
        (-1 : ℚ) ^ (J.card - K.card) * sliceWeight K J * ∏ z ∈ K, horizStripFactor X z =
        ∑ I ∈ K.powerset, (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J * gVal I := by
      intro K hK
      by_cases hKrem : IsHorizRemoval βD K
      · rw [hrec K hK hKrem, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by ring
      · rw [sliceWeight_eq_zero_of_not_horizRemoval hJ (Finset.mem_powerset.1 hK) hKrem]
        simp
    rw [Finset.sum_congr rfl hstep]
    have hswap : ∑ K ∈ J.powerset, ∑ I ∈ K.powerset,
          (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J * gVal I =
        ∑ I ∈ J.powerset, gVal I * ∑ K ∈ J.powerset.filter (I ⊆ ·),
          (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J := by
      have h1 : ∀ K ∈ J.powerset,
          ∑ I ∈ K.powerset, (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J * gVal I =
          ∑ I ∈ J.powerset, if I ⊆ K then
            (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J * gVal I else 0 := by
        intro K hK
        rw [← Finset.sum_filter]
        congr 1; ext I; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.1 hK), h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ => ?_
      split_ifs <;> ring
    rw [hswap]
    have hcollapse : ∀ I ∈ J.powerset,
        gVal I * (∑ K ∈ J.powerset.filter (I ⊆ ·),
          (-1 : ℚ) ^ (J.card - K.card) * sliceWeight I K * sliceWeight K J) =
        if I = J then gVal J else 0 := by
      intro I hI
      rw [sliceWeight_inversion hJ.cont_injOn (Finset.mem_powerset.1 hI)]
      split_ifs with hIJ
      · subst hIJ; ring
      · ring
    rw [Finset.sum_congr rfl hcollapse]
    simp
  have hdet := det_markedSwapMatrix_eq_sum X (sortedByContent J) (pairwise_sortedByContent hJ.contZ_injOn)
  rw [toFinset_sortedByContent] at hdet
  rw [← hdet] at hinv
  have hTvalJ : vertSwapTraceVal hp β ν J = Matrix.trace (Pj (μ := μ) (dRQ R') β' *
      SQ m p (by omega) * rep n μ (Cone.blockSwap a k)) := by
    simp only [vertSwapTraceVal, hJ, dite_true]
    rfl
  rw [markedSwapScalar, ite_eq_left_iff.2 (fun h => absurd ⟨hstrip, hJ, hJpos, hJp⟩ h)]
  simp only [gVal, hTvalJ] at hinv
  have hlen : (sortedByContent J).length = k := length_sortedByContent J
  have hch_ne : (p.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hJp).ne'
  have hpow2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hinv' : (((-1 : ℚ) ^ (sortedByContent J).length / vandermondeProd ((sortedByContent J).map cellCont)) *
      (markedSwapMatrix X (sortedByContent J)).det) =
      (-1 : ℚ) ^ k * (p.choose k : ℚ) * Matrix.trace (Pj (μ := μ) (dRQ R') β' *
        SQ m p (by omega) * rep n μ (Cone.blockSwap a k)) := hinv
  have hgoal : Matrix.trace (Pj (μ := μ) (dRQ R') β' *
      SQ m p (by omega) * rep n μ (Cone.blockSwap a k)) =
      (-1 : ℚ) ^ k * ((p.choose k : ℚ)⁻¹ *
        (((-1 : ℚ) ^ (sortedByContent J).length / vandermondeProd ((sortedByContent J).map cellCont)) *
          (markedSwapMatrix X (sortedByContent J)).det)) := by
    rw [hinv']
    have hch_inv : (p.choose k : ℚ)⁻¹ * (p.choose k : ℚ) = 1 := inv_mul_cancel₀ hch_ne
    calc Matrix.trace (Pj (μ := μ) (dRQ R') β' * SQ m p (by omega) * rep n μ (Cone.blockSwap a k))
        = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * ((p.choose k : ℚ)⁻¹ * (p.choose k : ℚ)) *
            Matrix.trace (Pj (μ := μ) (dRQ R') β' * SQ m p (by omega) * rep n μ (Cone.blockSwap a k)) := by
          rw [hpow2, hch_inv, one_mul, one_mul]
      _ = _ := by ring
  rw [hgoal]
  have hpow_len : (-1 : ℚ) ^ (sortedByContent J).length = (-1 : ℚ) ^ k := by rw [hlen]
  have hch_len : (p.choose (sortedByContent J).length : ℚ) = (p.choose k : ℚ) := by rw [hlen]
  dsimp only
  rw [hpow_len, hch_len]
  ring

end SeminormalTrace

/-! ### Section 5: Operator construction, positivity, and balance for marked Pieri swaps -/

section MarkedSwapPositivity

open Equiv Seminormal GZ Cone
open scoped ComplexOrder

/-- Embedding of `ℂ[S_L]` into `ℂ[S_n]` on the contiguous segment `[p, p + L)`. -/
private noncomputable def segAlg {n : ℕ} (p L : ℕ) (h : p + L ≤ n) :
    MonoidAlgebra ℂ (Perm (Fin L)) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin L))
    ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp (segHom p L h))

private theorem segAlg_single {n : ℕ} (p L : ℕ) (h : p + L ≤ n) (σ : Perm (Fin L)) (r : ℂ) :
    segAlg p L h (MonoidAlgebra.single σ r) = MonoidAlgebra.single (segHom p L h σ) r := by
  simp only [segAlg, MonoidAlgebra.lift_single, MonoidHom.comp_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem isSA_signIdem (p : ℕ) : IsSA (signIdem p) := by
  intro g
  simp only [signIdem, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Perm.sign_inv]

private theorem repA_segAlg_signIdem {n : ℕ} (m p : ℕ) (h : m + p ≤ n) (μ : YoungDiagram) :
    repA n μ (segAlg m p h (signIdem p)) = (SQ (n := n) (μ := μ) m p h).map (algebraMap ℚ ℂ) := by
  simp only [signIdem, map_sum, map_smul, segAlg_single, repA_single, one_smul, SQ]
  ext i j
  simp [Matrix.sum_apply, Matrix.map_apply]

private theorem sign_embedPerm {m n : ℕ} (h : m ≤ n) (σ : Perm (Fin m)) :
    Perm.sign (embedPerm h σ) = Perm.sign σ := by
  induction σ using Perm.swap_induction_on with
  | one =>
    have : embedPerm h (1 : Perm (Fin m)) = 1 := map_one (embedHom h)
    rw [this, map_one, map_one]
  | swap_mul σ i j hij ih =>
    have hmul : embedPerm h (Equiv.swap i j * σ) = embedPerm h (Equiv.swap i j) * embedPerm h σ :=
      map_mul (embedHom h) _ _
    have hsw : embedPerm h (Equiv.swap i j) = Equiv.swap (Fin.castLE h i) (Fin.castLE h j) := by
      ext x
      by_cases hx : x.val < m
      · have ex : x = Fin.castLE h ⟨x.val, hx⟩ := Fin.ext rfl
        rw [ex, embedPerm_apply_castLE]
        by_cases hxi : (⟨x.val, hx⟩ : Fin m) = i
        · subst hxi; simp [Equiv.swap_apply_left]
        · by_cases hxj : (⟨x.val, hx⟩ : Fin m) = j
          · subst hxj; simp [Equiv.swap_apply_right]
          · have h1 : Fin.castLE h ⟨x.val, hx⟩ ≠ Fin.castLE h i := fun e =>
              hxi (Fin.ext (by simpa using congrArg Fin.val e))
            have h2 : Fin.castLE h ⟨x.val, hx⟩ ≠ Fin.castLE h j := fun e =>
              hxj (Fin.ext (by simpa using congrArg Fin.val e))
            rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [embedPerm_apply_of_le h (Equiv.swap i j) (by omega)]
        have h1 : x ≠ Fin.castLE h i := fun e => by have := congrArg Fin.val e; simp at this; omega
        have h2 : x ≠ Fin.castLE h j := fun e => by have := congrArg Fin.val e; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hij' : Fin.castLE h i ≠ Fin.castLE h j := fun e =>
      hij (Fin.ext (by simpa using congrArg Fin.val e))
    rw [hmul, map_mul, map_mul, hsw, Perm.sign_swap hij, Perm.sign_swap hij', ih]

private theorem sign_segHom {n : ℕ} (m p : ℕ) (h : m + p ≤ n) (σ : Perm (Fin p)) :
    Perm.sign (segHom m p h σ) = Perm.sign σ :=
  Perm.sign_extendDomain σ (segEquiv m p h)

private theorem signTwist_blockLeftAlg {m n : ℕ} (h : m ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin m))) :
    signTwist (blockLeftAlg h x) = blockLeftAlg h (signTwist x) := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right, signTwist_single,
      signTwist_single, blockLeftAlg_single, blockPerm_one_right, sign_embedPerm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

private theorem signTwist_segAlg {n : ℕ} (m p : ℕ) (h : m + p ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin p))) :
    signTwist (segAlg m p h x) = segAlg m p h (signTwist x) := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, segAlg_single, signTwist_single, signTwist_single,
      segAlg_single, sign_segHom]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

private theorem suppIn_segAlg {n : ℕ} (m p : ℕ) (h : m + p ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin p))) :
    SuppIn (PresN m) (segAlg m p h x) := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, segAlg_single]
    refine SuppIn.single _ fun i => ?_
    by_cases hi : InSeg m p i
    · obtain ⟨j, rfl⟩ : ∃ j : Fin p, i = ⟨m + j.val, by omega⟩ :=
        ⟨⟨i.val - m, by simp only [InSeg] at hi; omega⟩,
          Fin.ext (by simp only [InSeg] at hi; simp; omega)⟩
      rw [segHom_apply_seg]
      simp
    · rw [segHom_apply_not _ _ _ _ hi]
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | smul r x hx => rw [map_smul]; exact hx.smul r

private theorem append_comp_embedPerm_gen {α : Type*} {m p : ℕ} (σ : Perm (Fin m))
    (fU : Fin m → α) (fN : Fin p → α) :
    Fin.append fU fN ∘ embedPerm (Nat.le_add_right m p) σ = Fin.append (fU ∘ σ) fN := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · have e : Fin.castAdd p i = Fin.castLE (Nat.le_add_right m p) i := Fin.ext rfl
    have e2 : ∀ k : Fin m, Fin.castLE (Nat.le_add_right m p) k = Fin.castAdd p k := fun _ => Fin.ext rfl
    simp only [Function.comp_apply, Fin.append_left]
    rw [e, embedPerm_apply_castLE, e2, Fin.append_left]
  · simp only [Function.comp_apply]
    rw [embedPerm_apply_of_le _ _ (by simp), Fin.append_right, Fin.append_right]

private theorem append_comp_segHom_gen {α : Type*} {m p : ℕ} (h : Perm (Fin p))
    (fU : Fin m → α) (fN : Fin p → α) :
    Fin.append fU fN ∘ segHom m p le_rfl h = Fin.append fU (fN ∘ h) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp only [Function.comp_apply]
    have hnot : ¬ InSeg m p (Fin.castAdd p i) := by simp [InSeg]
    rw [segHom_apply_not m p le_rfl h hnot, Fin.append_left, Fin.append_left]
  · simp only [Function.comp_apply]
    have e : Fin.natAdd m j = (⟨m + j.val, by omega⟩ : Fin (m + p)) := Fin.ext rfl
    have e2 : (⟨m + (h j).val, by omega⟩ : Fin (m + p)) = Fin.natAdd m (h j) := Fin.ext rfl
    rw [Fin.append_right, e, segHom_apply_seg, e2, Fin.append_right]; rfl

private theorem embedPerm_segHom_comm {m p : ℕ} (σ : Perm (Fin m)) (h : Perm (Fin p)) :
    embedPerm (Nat.le_add_right m p) σ * segHom m p le_rfl h =
      segHom m p le_rfl h * embedPerm (Nat.le_add_right m p) σ := by
  ext x
  have hid : Fin.append (Fin.castAdd p : Fin m → Fin (m + p)) (Fin.natAdd m) = id := by
    funext y; refine Fin.addCases (fun i => ?_) (fun j => ?_) y <;> simp
  have h1 := append_comp_embedPerm_gen σ (Fin.castAdd p : Fin m → Fin (m + p)) (Fin.natAdd m)
  have h2 := append_comp_segHom_gen (m := m) h (Fin.castAdd p : Fin m → Fin (m + p)) (Fin.natAdd m)
  rw [hid] at h1 h2
  have h3 := append_comp_segHom_gen (m := m) h ((Fin.castAdd p : Fin m → Fin (m + p)) ∘ σ) (Fin.natAdd m)
  have h4 := append_comp_embedPerm_gen σ (Fin.castAdd p : Fin m → Fin (m + p)) ((Fin.natAdd m) ∘ h)
  rw [← h1] at h3
  rw [← h2] at h4
  exact congrArg Fin.val (by simpa using congrFun (h3.trans h4.symm) x)

private theorem append_comp_blockSwap_gen {α : Type*} {a k r : ℕ}
    (fP : Fin a → α) (fO fN : Fin k → α) (fR : Fin r → α) :
    Fin.append (Fin.append fP fO) (Fin.append fN fR) ∘
        (blockSwap a k : Perm (Fin (a + k + (k + r)))) =
      Fin.append (Fin.append fP fN) (Fin.append fO fR) := by
  have hW : ∀ x : Fin (a + k + (k + r)), (blockSwap a k : Perm (Fin (a + k + (k + r)))) x =
      blockSwapFun a k x := fun _ => rfl
  funext x
  simp only [Function.comp_apply, hW]
  refine Fin.addCases (fun y => ?_) (fun z => ?_) x
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) y
    · have hv : (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val = i.val := rfl
      have hi := i.isLt
      have c1 : ¬ (a ≤ (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val ∧
          (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val < a + k ∧
          (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val + k < a + k + (k + r)) := by
        rw [hv]; omega
      have c2 : ¬ (a + k ≤ (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val ∧
          (Fin.castAdd (k + r) (Fin.castAdd k i) : Fin (a + k + (k + r))).val < a + k + k) := by
        rw [hv]; omega
      simp only [blockSwapFun, c1, c2, dite_false, Fin.append_left]
    · have hv : (Fin.castAdd (k + r) (Fin.natAdd a j) : Fin (a + k + (k + r))).val = a + j.val := rfl
      have hj := j.isLt
      have c1 : a ≤ (Fin.castAdd (k + r) (Fin.natAdd a j) : Fin (a + k + (k + r))).val ∧
          (Fin.castAdd (k + r) (Fin.natAdd a j) : Fin (a + k + (k + r))).val < a + k ∧
          (Fin.castAdd (k + r) (Fin.natAdd a j) : Fin (a + k + (k + r))).val + k < a + k + (k + r) := by
        rw [hv]; omega
      have hw : blockSwapFun a k (Fin.castAdd (k + r) (Fin.natAdd a j)) =
          Fin.natAdd (a + k) (Fin.castAdd r j) := by
        simp only [blockSwapFun, c1, and_self, dite_true]
        exact Fin.ext (show a + j.val + k = a + k + j.val by omega)
      simp only [hw, Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) z
    · have hv : (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val = a + k + j.val := rfl
      have hj := j.isLt
      have c1 : ¬ (a ≤ (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val ∧
          (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val < a + k ∧
          (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val + k < a + k + (k + r)) := by
        rw [hv]; omega
      have c2 : a + k ≤ (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val ∧
          (Fin.natAdd (a + k) (Fin.castAdd r j) : Fin (a + k + (k + r))).val < a + k + k := by
        rw [hv]; omega
      have hw : blockSwapFun a k (Fin.natAdd (a + k) (Fin.castAdd r j)) =
          Fin.castAdd (k + r) (Fin.natAdd a j) := by
        simp only [blockSwapFun, c1, c2, dite_false]
        exact Fin.ext (show a + k + j.val - k = a + j.val by omega)
      simp only [hw, Fin.append_left, Fin.append_right]
    · have hv : (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val = a + k + (k + l.val) := rfl
      have c1 : ¬ (a ≤ (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val ∧
          (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val < a + k ∧
          (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val + k < a + k + (k + r)) := by
        rw [hv]; omega
      have c2 : ¬ (a + k ≤ (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val ∧
          (Fin.natAdd (a + k) (Fin.natAdd k l) : Fin (a + k + (k + r))).val < a + k + k) := by
        rw [hv]; omega
      simp only [blockSwapFun, c1, c2, dite_false, Fin.append_right]

/-- **Generalized partial-swap positivity**: for any Gram matrix `A` on
`n = (a + k) + (k + r)` slots and self-adjoint `x₁ ∈ ℂ[S_{a+k}]`, `x₂ ∈ ℂ[S_{k+r}]`,
with `q = x₁ ⊗ x₂`, `Φ_A(q W q) ≥ 0` for the `k`-slot block swap `W = blockSwap a k`. -/
private theorem Phi_partialSwap_nonneg {n d a k r : ℕ} (hn : a + k + (k + r) = n)
    (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ l : Fin d, v i l * star (v j l))
    (x₁ : MonoidAlgebra ℂ (Perm (Fin (a + k)))) (h₁ : IsSA x₁)
    (x₂ : MonoidAlgebra ℂ (Perm (Fin (k + r)))) (h₂ : IsSA x₂) :
    0 ≤ Phi A (blockLeftAlg (by omega : a + k ≤ n) x₁ *
        segAlg (a + k) (k + r) (by omega) x₂ *
        MonoidAlgebra.single (blockSwap a k) 1 *
        (blockLeftAlg (by omega : a + k ≤ n) x₁ *
          segAlg (a + k) (k + r) (by omega) x₂)) := by
  subst hn
  let q₁ := blockLeftAlg (Nat.le_add_right (a + k) (k + r)) x₁
  let q₂ := segAlg (a + k) (k + r) le_rfl x₂
  have hq₁ : IsSA q₁ := by
    simp only [q₁]
    rw [blockLeftAlg_eq_lift]
    exact isSA_lift _ x₁ h₁
  have hq₂ : IsSA q₂ := isSA_lift _ x₂ h₂
  have hL1 : ∀ (F : (Fin (a + k + (k + r)) → Fin d) → ℂ) f, L q₁ F f =
      ∑ σ, x₁.coeff σ * F (f ∘ embedPerm (Nat.le_add_right (a + k) (k + r)) σ) := by
    intro F f
    simp only [q₁]
    rw [blockLeftAlg_eq_lift, L_lift]
    rfl
  have hL2 : ∀ (F : (Fin (a + k + (k + r)) → Fin d) → ℂ) f, L q₂ F f =
      ∑ h, x₂.coeff h * F (f ∘ segHom (a + k) (k + r) le_rfl h) := fun F f => L_lift _ _ _ _
  have hcomm : ∀ F : (Fin (a + k + (k + r)) → Fin d) → ℂ, L q₂ (L q₁ F) = L q₁ (L q₂ F) := by
    intro F
    funext f
    simp only [hL1, hL2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => ?_
    rw [Function.comp_assoc, Function.comp_assoc, ← Perm.coe_mul, ← Perm.coe_mul,
      embedPerm_segHom_comm]
    ring
  change 0 ≤ Phi A (q₁ * q₂ * MonoidAlgebra.single (blockSwap a k) 1 * (q₁ * q₂))
  rw [Phi_eq_inner v hA, L_mul, L_mul, L_mul, L_mul, inner_L _ hq₁, inner_L _ hq₂, hcomm]
  set G := L q₁ (L q₂ (Psi v))
  set ΨU : (Fin (a + k) → Fin d) → ℂ := fun fU => ∏ i, v (Fin.castAdd (k + r) i) (fU i)
  set ΨN : (Fin (k + r) → Fin d) → ℂ := fun fN => ∏ j, v (Fin.natAdd (a + k) j) (fN j)
  set u : (Fin (a + k) → Fin d) → ℂ := fun fU => ∑ σ, x₁.coeff σ * ΨU (fU ∘ σ)
  set w : (Fin (k + r) → Fin d) → ℂ := fun fN => ∑ h, x₂.coeff h * ΨN (fN ∘ h)
  have hPsi : ∀ fU fN, Psi v (Fin.append fU fN) = ΨU fU * ΨN fN := by
    intro fU fN
    simp only [Psi, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ΨU, ΨN]
  have hG : ∀ fU fN, G (Fin.append fU fN) = u fU * w fN := by
    intro fU fN
    simp only [G, hL1, hL2, append_comp_embedPerm_gen, append_comp_segHom_gen, hPsi, u, w,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hsum : Cone.inner G (L (MonoidAlgebra.single (blockSwap a k) 1) G) =
      ∑ fP : Fin a → Fin d, ∑ fO : Fin k → Fin d, ∑ fN₁ : Fin k → Fin d, ∑ fR : Fin r → Fin d,
        star (u (Fin.append fP fO) * w (Fin.append fN₁ fR)) *
          (u (Fin.append fP fN₁) * w (Fin.append fO fR)) := by
    simp only [Cone.inner, L_single]
    rw [← (Fin.appendEquiv (a + k) (k + r)).sum_comp, Fintype.sum_prod_type]
    rw [← (Fin.appendEquiv a k).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fP _ => Finset.sum_congr rfl fun fO _ => ?_
    rw [← (Fin.appendEquiv k r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fN₁ _ => Finset.sum_congr rfl fun fR _ => ?_
    show star (G (Fin.append (Fin.append fP fO) (Fin.append fN₁ fR))) *
      G (Fin.append (Fin.append fP fO) (Fin.append fN₁ fR) ∘ ⇑(blockSwap a k)) = _
    rw [append_comp_blockSwap_gen, hG, hG]
  rw [hsum]
  exact sum_star_mul_partialSwap_nonneg (fun fP fO => u (Fin.append fP fO))
    (fun fN₁ fR => w (Fin.append fN₁ fR))

/-- The vertical marked-swap operator `q W q ∈ ℂ[S_n]` for a legal horizontal removal `J ⊆ β`
with `1 ≤ |J| ≤ p ≤ n`. -/
private noncomputable def vertSwapOp {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJp : J.card ≤ p) :
    MonoidAlgebra ℂ (Perm (Fin n)) :=
  let m := n - p
  let k := J.card
  let a := m - k
  have hkm : k ≤ m := by
    have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
    rw [YoungDiagram.card_ofPartition] at h1; exact h1
  let γD := hJ.sdiffDiagram
  have hγD : γD.card = a := by
    simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
      YoungDiagram.card_ofPartition, a, m, k]
  let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
  let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
  let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
  let q : MonoidAlgebra ℂ (Perm (Fin n)) :=
    blockLeftAlg (by omega : a + k ≤ n) (xOne R' β') * segAlg m p (by omega) (signIdem p)
  q * MonoidAlgebra.single (blockSwap a k) 1 * q

/-- The horizontal marked-swap operator `(-1)^|J| · signTwist(vertSwapOp) ∈ ℂ[S_n]`. -/
private noncomputable def horizSwapOp {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJp : J.card ≤ p) :
    MonoidAlgebra ℂ (Perm (Fin n)) :=
  ((-1 : ℂ) ^ J.card) • signTwist (vertSwapOp hp β J hJ hJp)

private theorem coeff_one_vertSwapOp {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p) :
    (vertSwapOp hp β J hJ hJp).coeff 1 = 0 := by
  let m := n - p
  let k := J.card
  let a := m - k
  have hkm : k ≤ m := by
    have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
    rw [YoungDiagram.card_ofPartition] at h1; exact h1
  let γD := hJ.sdiffDiagram
  have hγD : γD.card = a := by
    simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
      YoungDiagram.card_ofPartition, a, m, k]
  let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
  let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
  let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
  let q : MonoidAlgebra ℂ (Perm (Fin n)) :=
    blockLeftAlg (by omega : a + k ≤ n) (xOne R' β') * segAlg m p (by omega) (signIdem p)
  have hsq : SuppIn (PresN m) q := by
    have h1 : SuppIn (PresN (a + k)) (blockLeftAlg (by omega : a + k ≤ n) (xOne R' β')) :=
      suppIn_bla _ _
    have h1' : SuppIn (PresN m) (blockLeftAlg (by omega : a + k ≤ n) (xOne R' β')) :=
      fun g hg i => by simpa [show a + k = m by omega] using h1 g hg i
    exact h1'.mul (suppIn_segAlg m p (by omega) (signIdem p))
  have hW : ¬ PresN m (blockSwap a k : Perm (Fin n)) := by
    intro hP
    have hlt : (⟨a, by omega⟩ : Fin n).val < m := by dsimp only; omega
    have h1 := (hP ⟨a, by omega⟩).1 hlt
    have hval : (blockSwap a k (⟨a, by omega⟩ : Fin n)).val = a + k := by
      change (blockSwapFun a k ⟨a, by omega⟩).val = a + k
      have c1 : a ≤ a ∧ a < a + k ∧ a + k < n := by omega
      simp [blockSwapFun, c1]
    omega
  change (q * MonoidAlgebra.single (blockSwap a k) 1 * q).coeff 1 = 0
  rw [coeff_mul_one]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_contra hne
  have h2 := hsq _ (right_ne_zero_of_mul hne)
  have h1 := left_ne_zero_of_mul hne
  rw [coeff_mul_fintype'] at h1
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hu2 := right_ne_zero_of_mul hu
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hu2
  have huW : blockSwap a k = u := by by_contra h'; exact hu2 (by simp [h'])
  subst huW
  have h3 := hsq _ (left_ne_zero_of_mul hu)
  have hprod := h2.mul h3
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hprod
  exact hW (by simpa using hprod.inv)

private theorem coeff_one_horizSwapOp {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p) :
    (horizSwapOp hp β J hJ hJp).coeff 1 = 0 := by
  simp only [horizSwapOp, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_signTwist,
    coeff_one_vertSwapOp hp β J hJ hJpos hJp, mul_zero]

private theorem segAlg_signIdem_congr {n m₁ m₂ p₁ p₂ : ℕ} (hm : m₁ = m₂) (hp : p₁ = p₂)
    (h₁ : m₁ + p₁ ≤ n) (h₂ : m₂ + p₂ ≤ n) :
    segAlg m₁ p₁ h₁ (signIdem p₁) = segAlg m₂ p₂ h₂ (signIdem p₂) := by
  subst hm; subst hp; rfl

private theorem segAlg_signTwist_signIdem_congr {n m₁ m₂ p₁ p₂ : ℕ} (hm : m₁ = m₂) (hp : p₁ = p₂)
    (h₁ : m₁ + p₁ ≤ n) (h₂ : m₂ + p₂ ≤ n) :
    segAlg m₁ p₁ h₁ (signTwist (signIdem p₁)) = segAlg m₂ p₂ h₂ (signTwist (signIdem p₂)) := by
  subst hm; subst hp; rfl

private theorem Phi_vertSwapOp_nonneg {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJp : J.card ≤ p)
    {d : ℕ} (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ l : Fin d, v i l * star (v j l)) :
    0 ≤ Phi A (vertSwapOp hp β J hJ hJp) := by
  let m := n - p
  let k := J.card
  let a := m - k
  have hkm : k ≤ m := by
    have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
    rw [YoungDiagram.card_ofPartition] at h1; exact h1
  let r := p - k
  have hkr : k + r = p := by omega
  have hnr : a + k + (k + r) = n := by omega
  let γD := hJ.sdiffDiagram
  have hγD : γD.card = a := by
    simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
      YoungDiagram.card_ofPartition, a, m, k]
  let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
  let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
  let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
  have hseg : segAlg (n := n) (a + k) (k + r) (by omega) (signIdem (k + r)) =
      segAlg (n := n) m p (by omega) (signIdem p) :=
    segAlg_signIdem_congr (by omega) hkr (by omega) (by omega)
  have hpos := Phi_partialSwap_nonneg hnr v hA (xOne R' β') (isSA_xOne R' β')
    (signIdem (k + r)) (isSA_signIdem (k + r))
  rw [hseg] at hpos
  exact hpos

private theorem Phi_horizSwapOp_nonneg {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJp : J.card ≤ p)
    {d : ℕ} (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ l : Fin d, v i l * star (v j l)) :
    0 ≤ Phi A (horizSwapOp hp β J hJ hJp) := by
  let m := n - p
  let k := J.card
  let a := m - k
  have hkm : k ≤ m := by
    have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
    rw [YoungDiagram.card_ofPartition] at h1; exact h1
  let r := p - k
  have hkr : k + r = p := by omega
  have hnr : a + k + (k + r) = n := by omega
  let γD := hJ.sdiffDiagram
  have hγD : γD.card = a := by
    simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
      YoungDiagram.card_ofPartition, a, m, k]
  let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
  let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
  let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
  have hsignW : ((Perm.sign (blockSwap a k : Perm (Fin n)) : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
    have hq := sign_blockSwap (n := n) a k (by omega)
    exact_mod_cast hq
  have hpow2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hrew : horizSwapOp hp β J hJ hJp =
      blockLeftAlg (by omega : a + k ≤ n) (signTwist (xOne R' β')) *
        segAlg m p (by omega) (signTwist (signIdem p)) *
        MonoidAlgebra.single (blockSwap a k) 1 *
        (blockLeftAlg (by omega : a + k ≤ n) (signTwist (xOne R' β')) *
          segAlg m p (by omega) (signTwist (signIdem p))) := by
    let q' := blockLeftAlg (by omega : a + k ≤ n) (signTwist (xOne R' β')) *
      segAlg m p (by omega) (signTwist (signIdem p))
    have h1 : horizSwapOp hp β J hJ hJp =
        ((-1 : ℂ) ^ k) • (q' * MonoidAlgebra.single (blockSwap a k) (1 * ((Perm.sign (blockSwap a k : Perm (Fin n)) : ℤ) : ℂ)) * q') := by
      unfold horizSwapOp vertSwapOp
      simp only [map_mul, signTwist_blockLeftAlg, signTwist_segAlg, signTwist_single]
      rfl
    rw [h1, one_mul, hsignW,
      show MonoidAlgebra.single (blockSwap a k : Perm (Fin n)) ((-1 : ℂ) ^ k) =
        ((-1 : ℂ) ^ k) • MonoidAlgebra.single (blockSwap a k : Perm (Fin n)) 1 by simp,
      mul_smul_comm, smul_mul_assoc, smul_smul, hpow2, one_smul]
  have hseg : segAlg (n := n) (a + k) (k + r) (by omega) (signTwist (signIdem (k + r))) =
      segAlg (n := n) m p (by omega) (signTwist (signIdem p)) :=
    segAlg_signTwist_signIdem_congr (by omega) hkr (by omega) (by omega)
  have hpos := Phi_partialSwap_nonneg hnr v hA (signTwist (xOne R' β'))
    (isSA_signTwist (isSA_xOne R' β')) (signTwist (signIdem (k + r)))
    (isSA_signTwist (isSA_signIdem (k + r)))
  rw [hseg, ← hrew] at hpos
  exact hpos

private theorem tau_vertSwapOp_conjugate {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (ν : Nat.Partition n) :
    tau ν.conjugate (vertSwapOp hp β J hJ hJp) =
      (((-1 : ℚ) ^ J.card *
        markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p : ℚ) : ℂ) := by
  let m := n - p
  let k := J.card
  let a := m - k
  have hkm : k ≤ m := by
    have h1 : J.card ≤ (YoungDiagram.ofPartition β).card := Finset.card_le_card hJ.1
    rw [YoungDiagram.card_ofPartition] at h1; exact h1
  let γD := hJ.sdiffDiagram
  have hγD : γD.card = a := by
    simp only [γD, IsHorizRemoval.sdiffDiagram, YoungDiagram.card, Finset.card_sdiff_of_subset hJ.1,
      YoungDiagram.card_ofPartition, a, m, k]
  let γ' : Nat.Partition a := (γD.toPartition hγD).conjugate
  let R' : SYT a (YoungDiagram.ofPartition γ') := ⟨tabCell γ', isStd_tabCell γ'⟩
  let β' : Nat.Partition (a + k) := partCast (by omega : m = a + k) β.conjugate
  let μ := YoungDiagram.ofPartition ν.conjugate
  let Q : Matrix (SYT n μ) (SYT n μ) ℚ := Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega)
  let RW : Matrix (SYT n μ) (SYT n μ) ℚ := rep n μ (blockSwap a k)
  have hP_SR : Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega) =
      SQ (n := n) m p (by omega) * Pj (μ := μ) (dRQ R') β' := by
    have h1 := Pj_comm_SQ_right (n := n) (μ := μ) (a := a) (s := k) (p := p) (by omega) R' β'
    have hm : a + k = m := by omega
    have hsq : SQ (n := n) (μ := μ) (a + k) p (by omega) = SQ (n := n) (μ := μ) m p (by omega) := by
      congr 1
    rwa [hsq] at h1
  have hQQ : Q * Q = Q := by
    calc Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega) *
          (Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega))
        = Pj (μ := μ) (dRQ R') β' * (SQ (n := n) m p (by omega) * Pj (μ := μ) (dRQ R') β') *
          SQ (n := n) m p (by omega) := by simp only [Matrix.mul_assoc]
      _ = (Pj (μ := μ) (dRQ R') β' * Pj (μ := μ) (dRQ R') β') *
          (SQ (n := n) m p (by omega) * SQ (n := n) m p (by omega)) := by
          rw [← hP_SR]; simp only [Matrix.mul_assoc]
      _ = Pj (μ := μ) (dRQ R') β' * SQ (n := n) m p (by omega) := by
          rw [Pj_mul_self (dRQ_idem R') β', SQ_mul_self (by omega)]
  have hrep : repA n μ (vertSwapOp hp β J hJ hJp) = (Q * RW * Q).map (algebraMap ℚ ℂ) := by
    unfold vertSwapOp
    simp only [map_mul, repA_bla_xOne, repA_segAlg_signIdem, repA_single, one_smul, Q, RW,
      Matrix.map_mul]
    rfl
  rw [tau_eq_trace_repA, show YoungDiagram.ofPartition ν.conjugate = μ from rfl, hrep,
    (AddMonoidHom.map_trace (algebraMap ℚ ℂ) _).symm]
  have htr : Matrix.trace (Q * RW * Q) = Matrix.trace (Q * RW) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ]
  rw [htr, eq_ratCast]
  exact congrArg ((↑) : ℚ → ℂ) (trace_vertSwap_eq_markedSwapScalar hp β J hJ hJpos hJp ν)

private theorem tau_vertSwapOp {n p : ℕ} (hp : p ≤ n)
    (βt : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition βt) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (ν : Nat.Partition n) :
    tau ν (vertSwapOp hp βt J hJ hJp) =
      (((-1 : ℚ) ^ J.card *
        markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p : ℚ) : ℂ) := by
  have h := tau_vertSwapOp_conjugate hp βt J hJ hJpos hJp ν.conjugate
  rwa [Nat.Partition.conjugate_conjugate] at h

private theorem tau_horizSwapOp {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (ν : Nat.Partition n) :
    tau ν (horizSwapOp hp β J hJ hJp) =
      (markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p : ℂ) := by
  have htau_smul : tau ν (horizSwapOp hp β J hJ hJp) =
      (-1 : ℂ) ^ J.card * tau ν (signTwist (vertSwapOp hp β J hJ hJp)) := by
    simp only [horizSwapOp, tau, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [htau_smul, tau_signTwist, tau_vertSwapOp_conjugate hp β J hJ hJpos hJp ν]
  push_cast
  have hpow2 : (-1 : ℂ) ^ J.card * (-1 : ℂ) ^ J.card = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℂ) ^ J.card * ((-1 : ℂ) ^ J.card * _)
      = ((-1 : ℂ) ^ J.card * (-1 : ℂ) ^ J.card) * _ := by ring
    _ = _ := by rw [hpow2, one_mul]

/-- General balance lemma: if `z.coeff 1 = 0`, then `∑ ν, spechtChar ν 1 * tau ν z = 0`. -/
private theorem sum_spechtChar_mul_tau_eq_zero {n : ℕ} (z : MonoidAlgebra ℂ (Perm (Fin n)))
    (h1 : z.coeff 1 = 0) :
    ∑ ν : Nat.Partition n, spechtChar ν 1 * tau ν z = 0 := by
  simp only [tau, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  have e : ∑ ν : Nat.Partition n, spechtChar ν 1 * (z.coeff g * spechtChar ν g) =
      z.coeff g * ∑ ν : Nat.Partition n, spechtChar ν g * spechtChar ν 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  rw [e, sum_spechtChar_mul_spechtChar]
  by_cases hg : g = 1
  · rw [hg, h1, zero_mul]
  · have : conjCount g 1 = 0 := by
      rw [conjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ hπ
      apply hg
      have := congrArg (fun x => π⁻¹ * x * π) hπ
      simpa [mul_assoc] using this
    rw [this, Nat.cast_zero, mul_zero]

/-- **Horizontal marked-swap balance**: `∑_ν f^ν a_ν(J) = 0`. -/
public theorem markedSwap_horiz_balance {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p) :
    ∑ ν : Nat.Partition n,
      (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
        markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p = 0 := by
  have hC := sum_spechtChar_mul_tau_eq_zero (horizSwapOp hp β J hJ hJp)
    (coeff_one_horizSwapOp hp β J hJ hJpos hJp)
  have hrew : ∀ ν : Nat.Partition n,
      spechtChar ν 1 * tau ν (horizSwapOp hp β J hJ hJp) =
        (((sytCount (YoungDiagram.ofPartition ν) : ℚ) *
          markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p : ℚ) : ℂ) := by
    intro ν
    rw [spechtChar_one_eq_sytCount, tau_horizSwapOp hp β J hJ hJpos hJp ν]
    push_cast; rfl
  simp only [hrew, ← Rat.cast_sum] at hC
  exact_mod_cast hC

/-- **Horizontal marked-swap PSD positivity**: for every complex PSD
matrix `A`, `∑_ν f^ν a_ν(J) Re(I_ν(A)) ≥ 0`. -/
public theorem markedSwap_horiz_psd_nonneg {n p : ℕ} (hp : p ≤ n)
    (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition β) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n,
      (sytCount (YoungDiagram.ofPartition ν) : ℝ) *
        (markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p : ℝ) *
        (normImmanant ν A).re := by
  have hcone := sum_tau_normImmanant_nonneg (horizSwapOp hp β J hJ hJp)
    (fun d v B hB => Phi_horizSwapOp_nonneg hp β J hJ hJp v hB) hA
  have hrew : ∀ ν : Nat.Partition n,
      spechtChar ν 1 * tau ν (horizSwapOp hp β J hJ hJp) =
        (((sytCount (YoungDiagram.ofPartition ν) : ℝ) *
          (markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p : ℝ) : ℝ) : ℂ) := by
    intro ν
    rw [spechtChar_one_eq_sytCount, tau_horizSwapOp hp β J hJ hJpos hJp ν]
    push_cast; rfl
  simp only [hrew] at hcone
  have hre := (Complex.le_def.1 hcone).1
  simpa [Complex.re_sum, Complex.re_ofReal_mul] using hre

/-- **Vertical marked-swap balance**: `∑_ν f^ν ((-1)^|J| a_{ν'}(J)) = 0`. -/
public theorem markedSwap_vert_balance {n p : ℕ} (hp : p ≤ n)
    (βt : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition βt) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p) :
    ∑ ν : Nat.Partition n,
      (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
        ((-1 : ℚ) ^ J.card *
          markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p) = 0 := by
  have hC := sum_spechtChar_mul_tau_eq_zero (vertSwapOp hp βt J hJ hJp)
    (coeff_one_vertSwapOp hp βt J hJ hJpos hJp)
  have hrew : ∀ ν : Nat.Partition n,
      spechtChar ν 1 * tau ν (vertSwapOp hp βt J hJ hJp) =
        (((sytCount (YoungDiagram.ofPartition ν) : ℚ) *
          ((-1 : ℚ) ^ J.card *
            markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p) : ℚ) : ℂ) := by
    intro ν
    rw [spechtChar_one_eq_sytCount, tau_vertSwapOp hp βt J hJ hJpos hJp ν]
    push_cast; rfl
  simp only [hrew, ← Rat.cast_sum] at hC
  exact_mod_cast hC

/-- **Vertical marked-swap PSD positivity**: for every complex PSD matrix `A`,
`∑_ν f^ν ((-1)^|J| a_{ν'}(J)) Re(I_ν(A)) ≥ 0`. -/
public theorem markedSwap_vert_psd_nonneg {n p : ℕ} (hp : p ≤ n)
    (βt : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ))
    (hJ : IsHorizRemoval (YoungDiagram.ofPartition βt) J) (hJpos : 1 ≤ J.card) (hJp : J.card ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n,
      (sytCount (YoungDiagram.ofPartition ν) : ℝ) *
        ((((-1 : ℚ) ^ J.card *
          markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p : ℚ) : ℝ)) *
        (normImmanant ν A).re := by
  have hcone := sum_tau_normImmanant_nonneg (vertSwapOp hp βt J hJ hJp)
    (fun d v B hB => Phi_vertSwapOp_nonneg hp βt J hJ hJp v hB) hA
  let q : Nat.Partition n → ℚ := fun ν =>
    (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
      ((-1 : ℚ) ^ J.card *
        markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p)
  have hrew : ∀ ν : Nat.Partition n,
      spechtChar ν 1 * tau ν (vertSwapOp hp βt J hJ hJp) = ((q ν : ℝ) : ℂ) := by
    intro ν
    rw [spechtChar_one_eq_sytCount, tau_vertSwapOp hp βt J hJ hJpos hJp ν]
    simp only [q, Rat.cast_mul, Rat.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ratCast]
  simp only [hrew] at hcone
  have hre := (Complex.le_def.1 hcone).1
  simp only [Complex.zero_re, Complex.re_sum, Complex.re_ofReal_mul] at hre
  simpa only [q, Rat.cast_mul, Rat.cast_natCast] using hre

end MarkedSwapPositivity

/-! ### Section 6: Transparent certificate definitions and soundness theorems -/

public section CertificateSoundness

/-- An elementary certificate column for order `n`, directly matching the archive format in `paper/paper.tex`/pieri_audit.py`, `paper/paper.tex`/audit_strict.py`, and `paper/paper.tex`:
* `horizSwap p β J`: horizontal marked Pieri swap from base `β ⊢ n - p` with removed set `J ⊆ β`.
* `vertSwap p βt J`: vertical marked Pieri swap (sign twist on transpose `βt ⊢ n - p`).
* `purePeel p r lam mu`: pure peeling step. -/
inductive TableauColumn (n : ℕ) where
  | horizSwap (p : ℕ) (β : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ)) : TableauColumn n
  | vertSwap (p : ℕ) (βt : Nat.Partition (n - p)) (J : Finset (ℕ × ℕ)) : TableauColumn n
  | purePeel (p r : ℕ) (lam mu : Nat.Partition n) : TableauColumn n

/-- Legality predicate for an elementary `TableauColumn n`. -/
@[expose] def TableauColumn.IsValid {n : ℕ} : TableauColumn n → Prop
  | .horizSwap p β J =>
      p ≤ n ∧ IsHorizRemoval (YoungDiagram.ofPartition β) J ∧ 1 ≤ J.card ∧ J.card ≤ p
  | .vertSwap p βt J =>
      p ≤ n ∧ IsHorizRemoval (YoungDiagram.ofPartition βt) J ∧ 1 ≤ J.card ∧ J.card ≤ p
  | .purePeel p r lam mu =>
      1 ≤ p ∧ p ≤ r ∧
      (YoungDiagram.ofPartition lam).colLen 0 = r + 1 ∧
      (YoungDiagram.ofPartition lam).rowLen r = p ∧
      p ≤ (YoungDiagram.ofPartition lam).rowLen (r - 1) ∧
      ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
        if i < p then (YoungDiagram.ofPartition lam).rowLen i + 1
        else if i < r then (YoungDiagram.ofPartition lam).rowLen i
        else 0

/-- A finite list of `(column, weight)` pairs representing a tableau-exit certificate. -/
abbrev TableauExitCert (n : ℕ) := List (TableauColumn n × ℚ)

/-- Exact rational coefficient of a single `TableauColumn n` at partition `ν ⊢ n`, with `f^ν`
computed by the hook-length formula `sytCount`. -/
@[expose] noncomputable def tableauColEntry {n : ℕ} (col : TableauColumn n) (ν : Nat.Partition n) : ℚ :=
  match col with
  | .horizSwap p β J =>
      (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
        markedSwapScalar (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) J p
  | .vertSwap p βt J =>
      (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
        ((-1 : ℚ) ^ J.card *
          markedSwapScalar (YoungDiagram.ofPartition βt) (YoungDiagram.ofPartition ν.conjugate) J p)
  | .purePeel _ _ lam mu =>
      (if ν = mu then (1 : ℚ) else 0) - (if ν = lam then 1 else 0)

/-- Exact rational coefficient of a `TableauExitCert n` at partition `ν ⊢ n`. -/
@[expose] noncomputable def tableauCertEntry {n : ℕ} (cert : TableauExitCert n) (ν : Nat.Partition n) : ℚ :=
  (cert.map fun cw => cw.2 * tableauColEntry cw.1 ν).sum

/-- Strong tableau-exit certificate validity: all weights are nonnegative, all columns are legal,
`lam` has strictly negative entry, every `ν ≠ lam` has nonnegative entry, and every `ν ≠ lam` with
strictly positive entry satisfies `target ν`. -/
@[expose] def TableauExitStrongValid {n : ℕ} (lam : Nat.Partition n)
    (target : Nat.Partition n → Prop) (cert : TableauExitCert n) : Prop :=
  (∀ cw ∈ cert, 0 ≤ cw.2 ∧ cw.1.IsValid) ∧
  tableauCertEntry cert lam < 0 ∧
  (∀ ν : Nat.Partition n, ν ≠ lam → 0 ≤ tableauCertEntry cert ν) ∧
  (∀ ν : Nat.Partition n, ν ≠ lam → 0 < tableauCertEntry cert ν → target ν)

/-- Weak tableau-exit certificate validity: all weights are nonnegative,
all columns are legal, `lam` has strictly negative entry, every `ν ≠ lam` has nonnegative entry,
and at least one `ν ≠ lam` with strictly positive entry satisfies `target ν`. -/
@[expose] def TableauExitWeakValid {n : ℕ} (lam : Nat.Partition n)
    (target : Nat.Partition n → Prop) (cert : TableauExitCert n) : Prop :=
  (∀ cw ∈ cert, 0 ≤ cw.2 ∧ cw.1.IsValid) ∧
  tableauCertEntry cert lam < 0 ∧
  (∀ ν : Nat.Partition n, ν ≠ lam → 0 ≤ tableauCertEntry cert ν) ∧
  (∃ ν : Nat.Partition n, ν ≠ lam ∧ 0 < tableauCertEntry cert ν ∧ target ν)

theorem tableauCol_balance {n : ℕ} (col : TableauColumn n) (hval : col.IsValid) :
    ∑ ν : Nat.Partition n, tableauColEntry col ν = 0 := by
  cases col with
  | horizSwap p β J =>
    obtain ⟨hp, hJ, hJpos, hJp⟩ := hval
    exact markedSwap_horiz_balance hp β J hJ hJpos hJp
  | vertSwap p βt J =>
    obtain ⟨hp, hJ, hJpos, hJp⟩ := hval
    exact markedSwap_vert_balance hp βt J hJ hJpos hJp
  | purePeel p r lam mu =>
    simp [tableauColEntry, Finset.sum_sub_distrib]

theorem tableauCol_psd_nonneg {n : ℕ} (col : TableauColumn n) (hval : col.IsValid)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (tableauColEntry col ν : ℝ) * (normImmanant ν A).re := by
  cases col with
  | horizSwap p β J =>
    obtain ⟨hp, hJ, hJpos, hJp⟩ := hval
    simpa [tableauColEntry] using markedSwap_horiz_psd_nonneg hp β J hJ hJpos hJp A hA
  | vertSwap p βt J =>
    obtain ⟨hp, hJ, hJpos, hJp⟩ := hval
    simpa [tableauColEntry] using markedSwap_vert_psd_nonneg hp βt J hJ hJpos hJp A hA
  | purePeel p r lam mu =>
    obtain ⟨hp, hpr, hcol, hlast, hprev, hmu⟩ := hval
    have hle := pure_peeling_immanant_le hp lam mu r hpr hcol hlast hprev hmu A hA
    have hsum : ∑ ν : Nat.Partition n,
        (((if ν = mu then (1 : ℚ) else 0) - (if ν = lam then 1 else 0) : ℚ) : ℝ) *
          (normImmanant ν A).re =
        (normImmanant mu A).re - (normImmanant lam A).re := by
      simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∀ x : Nat.Partition n,
          ∑ ν : Nat.Partition n, ((if ν = x then (1 : ℚ) else 0 : ℚ) : ℝ) * (normImmanant ν A).re =
          (normImmanant x A).re := fun x => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro ν _ hν; simp [hν]
        · simp
      rw [h1 mu, h1 lam]
    simp only [tableauColEntry]
    rw [hsum]
    linarith

theorem tableauCert_balance {n : ℕ} (cert : TableauExitCert n)
    (hvalid : ∀ cw ∈ cert, cw.1.IsValid) :
    ∑ ν : Nat.Partition n, tableauCertEntry cert ν = 0 := by
  induction cert with
  | nil => simp [tableauCertEntry]
  | cons cw tl ih =>
    have hstep : ∀ ν : Nat.Partition n,
        tableauCertEntry (cw :: tl) ν = cw.2 * tableauColEntry cw.1 ν + tableauCertEntry tl ν :=
      fun _ => rfl
    simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [tableauCol_balance cw.1 (hvalid cw List.mem_cons_self),
      ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))]
    ring

theorem tableauCert_psd_nonneg {n : ℕ} (cert : TableauExitCert n)
    (hvalid : ∀ cw ∈ cert, 0 ≤ cw.2 ∧ cw.1.IsValid)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (tableauCertEntry cert ν : ℝ) * (normImmanant ν A).re := by
  induction cert with
  | nil => simp [tableauCertEntry]
  | cons cw tl ih =>
    have hstep : ∀ ν : Nat.Partition n,
        (tableauCertEntry (cw :: tl) ν : ℝ) * (normImmanant ν A).re =
          (cw.2 : ℝ) * ((tableauColEntry cw.1 ν : ℝ) * (normImmanant ν A).re) +
            (tableauCertEntry tl ν : ℝ) * (normImmanant ν A).re := fun ν => by
      change ((cw.2 * tableauColEntry cw.1 ν + tableauCertEntry tl ν : ℚ) : ℝ) *
        (normImmanant ν A).re = _
      push_cast; ring
    simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcw := hvalid cw List.mem_cons_self
    have h1 : 0 ≤ (cw.2 : ℝ) * ∑ ν : Nat.Partition n,
        (tableauColEntry cw.1 ν : ℝ) * (normImmanant ν A).re :=
      mul_nonneg (by exact_mod_cast hcw.1) (tableauCol_psd_nonneg cw.1 hcw.2 A hA)
    have h2 := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    linarith

/-- **Strong tableau-exit soundness**: a strongly valid certificate for `lam` into `target` yields
a fixed probability vector `w` supported on `{ν | target ν}` such that
`Re I_lam(A) ≤ ∑_ν w(ν) Re I_ν(A)` for every complex PSD matrix `A`. -/
theorem tableauExitStrong_sound {n : ℕ} {lam : Nat.Partition n}
    {target : Nat.Partition n → Prop} {cert : TableauExitCert n}
    (hcert : TableauExitStrongValid lam target cert) :
    ∃ w : Nat.Partition n → ℝ,
      (∀ ν, 0 ≤ w ν) ∧
      (∑ ν, w ν = 1) ∧
      (∀ ν, w ν ≠ 0 → target ν) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  obtain ⟨hcols, hlam_neg, hother_nn, hsupp⟩ := hcert
  let c : Nat.Partition n → ℝ := fun ν => (tableauCertEntry cert ν : ℝ)
  have hlam_negR : c lam < 0 := by dsimp only [c]; exact_mod_cast hlam_neg
  have hden_pos : 0 < -c lam := by linarith
  have hbal : ∑ ν : Nat.Partition n, c ν = 0 := by
    have hQ := tableauCert_balance cert (fun cw hcw => (hcols cw hcw).2)
    have hR : ((∑ ν : Nat.Partition n, tableauCertEntry cert ν : ℚ) : ℝ) = 0 := by exact_mod_cast hQ
    simpa [c] using hR
  let w : Nat.Partition n → ℝ := fun ν => if ν = lam then 0 else c ν / (-c lam)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro ν
    dsimp only [w]
    split_ifs with hν
    · exact le_rfl
    · exact div_nonneg (by dsimp only [c]; exact_mod_cast hother_nn ν hν) hden_pos.le
  · have hsum_w : ∑ ν : Nat.Partition n, w ν =
        (∑ ν ∈ Finset.univ.erase lam, c ν) / (-c lam) := by
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam)]
      have hwlam : w lam = 0 := by simp [w]
      rw [hwlam, zero_add]
      refine Finset.sum_congr rfl fun ν hν => ?_
      simp [w, Finset.ne_of_mem_erase hν]
    have hsum_erase : ∑ ν ∈ Finset.univ.erase lam, c ν = -c lam := by
      have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ lam)
      linarith
    rw [hsum_w, hsum_erase, div_self hden_pos.ne']
  · intro ν hne
    dsimp only [w] at hne
    by_cases hν : ν = lam
    · simp [hν] at hne
    · simp only [hν, ite_false] at hne
      have hc_ne : c ν ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
      have hc_nn : 0 ≤ c ν := by dsimp only [c]; exact_mod_cast hother_nn ν hν
      have hc_pos : 0 < tableauCertEntry cert ν := by
        have hlt : 0 < (tableauCertEntry cert ν : ℝ) := lt_of_le_of_ne hc_nn hc_ne.symm
        exact_mod_cast hlt
      exact hsupp ν hν hc_pos
  · intro A hA
    have hpsd := tableauCert_psd_nonneg cert hcols A hA
    have hsplit : ∑ ν : Nat.Partition n, c ν * (normImmanant ν A).re =
        c lam * (normImmanant lam A).re +
          ∑ ν ∈ Finset.univ.erase lam, c ν * (normImmanant ν A).re :=
      (Finset.add_sum_erase Finset.univ (fun ν => c ν * (normImmanant ν A).re)
        (Finset.mem_univ lam)).symm
    have hsum_wA : ∑ ν : Nat.Partition n, w ν * (normImmanant ν A).re =
        (∑ ν ∈ Finset.univ.erase lam, c ν * (normImmanant ν A).re) / (-c lam) := by
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam)]
      have hwlam : w lam = 0 := by simp [w]
      rw [hwlam, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun ν hν => ?_
      simp only [w, Finset.ne_of_mem_erase hν, ite_false]
      ring
    rw [hsum_wA, le_div_iff₀ hden_pos]
    change 0 ≤ ∑ ν : Nat.Partition n, c ν * (normImmanant ν A).re at hpsd
    rw [hsplit] at hpsd
    linarith

/-- **Weak tableau-exit soundness**: if a weakly valid certificate for `lam` has at least
one strictly positive target entry, and `lam` maximizes `Re I_·(A)` for a complex PSD matrix `A`,
then some `ν` satisfying `target ν` achieves the exact same immanant value as `lam`. -/
theorem tableauExitWeak_sound {n : ℕ} {lam : Nat.Partition n}
    {target : Nat.Partition n → Prop} {cert : TableauExitCert n}
    (hcert : TableauExitWeakValid lam target cert)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant lam A).re) :
    ∃ ν : Nat.Partition n, target ν ∧ (normImmanant lam A).re = (normImmanant ν A).re := by
  obtain ⟨hcols, _, hother_nn, ⟨ν0, hν0_ne, hν0_pos, hν0_tgt⟩⟩ := hcert
  let c : Nat.Partition n → ℝ := fun ν => (tableauCertEntry cert ν : ℝ)
  have hbal : ∑ ν : Nat.Partition n, c ν = 0 := by
    have hQ := tableauCert_balance cert (fun cw hcw => (hcols cw hcw).2)
    have hR : ((∑ ν : Nat.Partition n, tableauCertEntry cert ν : ℚ) : ℝ) = 0 := by exact_mod_cast hQ
    simpa [c] using hR
  have hpsd : 0 ≤ ∑ ν : Nat.Partition n, c ν * (normImmanant ν A).re :=
    tableauCert_psd_nonneg cert hcols A hA
  have hdiff : ∑ ν : Nat.Partition n, c ν * ((normImmanant lam A).re - (normImmanant ν A).re) ≤ 0 := by
    have h1 : ∑ ν : Nat.Partition n, c ν * ((normImmanant lam A).re - (normImmanant ν A).re) =
        (∑ ν : Nat.Partition n, c ν) * (normImmanant lam A).re -
          ∑ ν : Nat.Partition n, c ν * (normImmanant ν A).re := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, hbal, zero_mul, zero_sub]
    linarith
  have hterm_nn : ∀ ν ∈ Finset.univ,
      0 ≤ c ν * ((normImmanant lam A).re - (normImmanant ν A).re) := by
    intro ν _
    by_cases hν : ν = lam
    · subst hν; simp
    · exact mul_nonneg (by dsimp only [c]; exact_mod_cast hother_nn ν hν) (sub_nonneg.2 (hmax ν))
  have hsum_zero : ∑ ν : Nat.Partition n, c ν * ((normImmanant lam A).re - (normImmanant ν A).re) = 0 :=
    le_antisymm hdiff (Finset.sum_nonneg hterm_nn)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hsum_zero ν0 (Finset.mem_univ ν0)
  have hc0_pos : (0 : ℝ) < c ν0 := by dsimp only [c]; exact_mod_cast hν0_pos
  have hsub0 : (normImmanant lam A).re - (normImmanant ν0 A).re = 0 :=
    (mul_eq_zero.1 hterm_zero).resolve_left hc0_pos.ne'
  exact ⟨ν0, hν0_tgt, sub_eq_zero.1 hsub0⟩

end CertificateSoundness

/-! ### Section 7: End-to-end concrete smoke test at `n = 4` -/

section SmokeTest

private theorem markedSwapScalar_singleton (β ν : YoungDiagram) (z : ℕ × ℕ) (p : ℕ) :
    markedSwapScalar β ν {z} p =
      if IsHorizStrip β ν p ∧ IsHorizRemoval β {z} ∧ 1 ≤ p then
        (horizStripFactor (ν.cells \ β.cells) z - 1) / (p : ℚ)
      else 0 := by
  unfold markedSwapScalar
  have hcard : ({z} : Finset (ℕ × ℕ)).card = 1 := Finset.card_singleton z
  have hsort : sortedByContent ({z} : Finset (ℕ × ℕ)) = [z] := by
    have hlen : (sortedByContent ({z} : Finset (ℕ × ℕ))).length = 1 := by
      rw [length_sortedByContent, hcard]
    rcases hL : sortedByContent ({z} : Finset (ℕ × ℕ)) with _ | ⟨x, tl⟩
    · simp [hL] at hlen
    · rcases tl with _ | ⟨y, tl'⟩
      · have hx : x ∈ ({z} : Finset (ℕ × ℕ)) := by
          rw [← mem_sortedByContent, hL]; exact List.mem_cons_self
        rw [Finset.mem_singleton.1 hx]
      · simp [hL] at hlen
  by_cases hcond : IsHorizStrip β ν p ∧ IsHorizRemoval β {z} ∧ 1 ≤ p
  · have hfull : IsHorizStrip β ν p ∧ IsHorizRemoval β {z} ∧ 1 ≤ ({z} : Finset (ℕ × ℕ)).card ∧
        ({z} : Finset (ℕ × ℕ)).card ≤ p := ⟨hcond.1, hcond.2.1, by simp, by simp [hcond.2.2]⟩
    simp only [hcond, hfull, and_self, ite_true]
    have hdet : (markedSwapMatrix (ν.cells \ β.cells) (sortedByContent {z})).det =
        1 - horizStripFactor (ν.cells \ β.cells) z := by
      rw [hsort, Matrix.det_fin_one]
      simp [markedSwapMatrix]
    have hv : vandermondeProd (List.map cellCont (sortedByContent {z})) = 1 := by
      rw [hsort]; simp [vandermondeProd, List.map]
    rw [hdet, hv, hsort]
    simp only [List.length_singleton, pow_one, Nat.choose_one_right, mul_one]
    ring
  · have hnot : ¬(IsHorizStrip β ν p ∧ IsHorizRemoval β {z} ∧ 1 ≤ ({z} : Finset (ℕ × ℕ)).card ∧
        ({z} : Finset (ℕ × ℕ)).card ≤ p) := by
      intro h; exact hcond ⟨h.1, h.2.1, by simpa [hcard] using h.2.2.2⟩
    rw [ite_eq_right_iff.2 (fun h => absurd h hnot), ite_eq_right_iff.2 (fun h => absurd h hcond)]

private def p4_4 : Nat.Partition 4 := ⟨([4] : List ℕ), by decide, by decide⟩
private def p4_31 : Nat.Partition 4 := ⟨([3, 1] : List ℕ), by decide, by decide⟩
private def p4_22 : Nat.Partition 4 := ⟨([2, 2] : List ℕ), by decide, by decide⟩
private def p4_211 : Nat.Partition 4 := ⟨([2, 1, 1] : List ℕ), by decide, by decide⟩
private def p4_1111 : Nat.Partition 4 := ⟨([1, 1, 1, 1] : List ℕ), by decide, by decide⟩
private def p2_2 : Nat.Partition 2 := ⟨([2] : List ℕ), by decide, by decide⟩
private def p3_3 : Nat.Partition 3 := ⟨([3] : List ℕ), by decide, by decide⟩

private theorem indiscrete4_eq : Nat.Partition.indiscrete 4 = p4_4 := by
  apply Nat.Partition.ext
  change (Nat.Partition.ofSums 4 {4} (by simp)).parts = ({4} : Multiset ℕ)
  simp [Nat.Partition.ofSums]

private theorem cells_ofPartition_eq {n : ℕ} (p : Nat.Partition n) (L : List ℕ)
    (hL : p.parts.sort (· ≥ ·) = L) :
    (YoungDiagram.ofPartition p).cells = YoungDiagram.cellsOfRowLens L := by
  simp only [YoungDiagram.ofPartition, YoungDiagram.ofRowLens, hL]

private theorem rowLen_eq_of_cells (D : YoungDiagram) (i k : ℕ)
    (h1 : ∀ j < k, (i, j) ∈ D.cells) (h2 : (i, k) ∉ D.cells) : D.rowLen i = k := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    exact h2 ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 hgt))
  · by_contra hlt; push Not at hlt
    have hmem : (i, D.rowLen i) ∈ D := (YoungDiagram.mem_cells _).1 (h1 _ hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 hmem)

private theorem colLen_eq_of_cells (D : YoungDiagram) (j k : ℕ)
    (h1 : ∀ i < k, (i, j) ∈ D.cells) (h2 : (k, j) ∉ D.cells) : D.colLen j = k := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    exact h2 ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 hgt))
  · by_contra hlt; push Not at hlt
    have hmem : (D.colLen j, j) ∈ D := (YoungDiagram.mem_cells _).1 (h1 _ hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1 hmem)

private theorem cells_p4_4 :
    (YoungDiagram.ofPartition p4_4).cells = {(0, 0), (0, 1), (0, 2), (0, 3)} := by
  rw [cells_ofPartition_eq p4_4 [4]
    (by rw [p4_4, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p4_31 :
    (YoungDiagram.ofPartition p4_31).cells = {(0, 0), (0, 1), (0, 2), (1, 0)} := by
  rw [cells_ofPartition_eq p4_31 [3, 1]
    (by rw [p4_31, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p4_22 :
    (YoungDiagram.ofPartition p4_22).cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  rw [cells_ofPartition_eq p4_22 [2, 2]
    (by rw [p4_22, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p4_211 :
    (YoungDiagram.ofPartition p4_211).cells = {(0, 0), (0, 1), (1, 0), (2, 0)} := by
  rw [cells_ofPartition_eq p4_211 [2, 1, 1]
    (by rw [p4_211, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p4_1111 :
    (YoungDiagram.ofPartition p4_1111).cells = {(0, 0), (1, 0), (2, 0), (3, 0)} := by
  rw [cells_ofPartition_eq p4_1111 [1, 1, 1, 1]
    (by rw [p4_1111, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p2_2 :
    (YoungDiagram.ofPartition p2_2).cells = {(0, 0), (0, 1)} := by
  rw [cells_ofPartition_eq p2_2 [2]
    (by rw [p2_2, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem cells_p3_3 :
    (YoungDiagram.ofPartition p3_3).cells = {(0, 0), (0, 1), (0, 2)} := by
  rw [cells_ofPartition_eq p3_3 [3]
    (by rw [p3_3, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) (by decide))]
  decide

private theorem conj_p4_4 : p4_4.conjugate = p4_1111 := by
  apply Nat.Partition.ext
  have hD : YoungDiagram.ofPartition p4_4.conjugate = YoungDiagram.ofPartition p4_1111 := by
    ext ⟨i, j⟩
    have h1 : (i, j) ∈ (YoungDiagram.ofPartition p4_4.conjugate).cells ↔
        (j, i) ∈ (YoungDiagram.ofPartition p4_4).cells := by
      simp [Nat.Partition.conjugate, YoungDiagram.mem_transpose, YoungDiagram.mem_cells]
    rw [h1, cells_p4_4, cells_p4_1111]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have := congrArg (fun D => D.rowLens) hD
  simpa [YoungDiagram.rowLens_ofPartition_eq_sort_parts] using
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) this

private theorem conj_p4_1111 : p4_1111.conjugate = p4_4 := by
  rw [← conj_p4_4, Nat.Partition.conjugate_conjugate]

private theorem conj_p4_31 : p4_31.conjugate = p4_211 := by
  apply Nat.Partition.ext
  have hD : YoungDiagram.ofPartition p4_31.conjugate = YoungDiagram.ofPartition p4_211 := by
    ext ⟨i, j⟩
    have h1 : (i, j) ∈ (YoungDiagram.ofPartition p4_31.conjugate).cells ↔
        (j, i) ∈ (YoungDiagram.ofPartition p4_31).cells := by
      simp [Nat.Partition.conjugate, YoungDiagram.mem_transpose, YoungDiagram.mem_cells]
    rw [h1, cells_p4_31, cells_p4_211]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have := congrArg (fun D => D.rowLens) hD
  simpa [YoungDiagram.rowLens_ofPartition_eq_sort_parts] using
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) this

private theorem conj_p4_211 : p4_211.conjugate = p4_31 := by
  rw [← conj_p4_31, Nat.Partition.conjugate_conjugate]

private theorem conj_p4_22 : p4_22.conjugate = p4_22 := by
  apply Nat.Partition.ext
  have hD : YoungDiagram.ofPartition p4_22.conjugate = YoungDiagram.ofPartition p4_22 := by
    ext ⟨i, j⟩
    have h1 : (i, j) ∈ (YoungDiagram.ofPartition p4_22.conjugate).cells ↔
        (j, i) ∈ (YoungDiagram.ofPartition p4_22).cells := by
      simp [Nat.Partition.conjugate, YoungDiagram.mem_transpose, YoungDiagram.mem_cells]
    rw [h1, cells_p4_22]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have := congrArg (fun D => D.rowLens) hD
  simpa [YoungDiagram.rowLens_ofPartition_eq_sort_parts] using
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) this

private theorem sytCount_p4_4 : sytCount (YoungDiagram.ofPartition p4_4) = 1 := by
  have h := sytCount_mul_prod_hookLength (YoungDiagram.ofPartition p4_4)
  rw [YoungDiagram.card_ofPartition, cells_p4_4] at h
  have hr0 : (YoungDiagram.ofPartition p4_4).rowLen 0 = 4 :=
    rowLen_eq_of_cells _ 0 4 (fun j hj => by rw [cells_p4_4]; interval_cases j <;> decide)
      (by rw [cells_p4_4]; decide)
  have hc : ∀ j < 4, (YoungDiagram.ofPartition p4_4).colLen j = 1 := fun j hj =>
    colLen_eq_of_cells _ j 1 (fun i hi => by rw [cells_p4_4]; interval_cases i; interval_cases j <;> decide)
      (by rw [cells_p4_4]; interval_cases j <;> decide)
  have hprod : ∏ c ∈ ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (ℕ × ℕ)),
      hookLength (YoungDiagram.ofPartition p4_4) c = 24 := by
    simp [Finset.prod_insert, hookLength, hr0, hc 0 (by omega), hc 1 (by omega),
      hc 2 (by omega), hc 3 (by omega)]
  rw [hprod] at h; norm_num at h; omega

private theorem sytCount_p4_1111 : sytCount (YoungDiagram.ofPartition p4_1111) = 1 := by
  rw [← conj_p4_4, show YoungDiagram.ofPartition p4_4.conjugate = (YoungDiagram.ofPartition p4_4).transpose by
    simp [Nat.Partition.conjugate], sytCount_transpose, sytCount_p4_4]

private theorem sytCount_p4_31 : sytCount (YoungDiagram.ofPartition p4_31) = 3 := by
  have h := sytCount_mul_prod_hookLength (YoungDiagram.ofPartition p4_31)
  rw [YoungDiagram.card_ofPartition, cells_p4_31] at h
  have hr0 : (YoungDiagram.ofPartition p4_31).rowLen 0 = 3 :=
    rowLen_eq_of_cells _ 0 3 (fun j hj => by rw [cells_p4_31]; interval_cases j <;> decide)
      (by rw [cells_p4_31]; decide)
  have hr1 : (YoungDiagram.ofPartition p4_31).rowLen 1 = 1 :=
    rowLen_eq_of_cells _ 1 1 (fun j hj => by rw [cells_p4_31]; interval_cases j; decide)
      (by rw [cells_p4_31]; decide)
  have hc0 : (YoungDiagram.ofPartition p4_31).colLen 0 = 2 :=
    colLen_eq_of_cells _ 0 2 (fun i hi => by rw [cells_p4_31]; interval_cases i <;> decide)
      (by rw [cells_p4_31]; decide)
  have hc1 : (YoungDiagram.ofPartition p4_31).colLen 1 = 1 :=
    colLen_eq_of_cells _ 1 1 (fun i hi => by rw [cells_p4_31]; interval_cases i; decide)
      (by rw [cells_p4_31]; decide)
  have hc2 : (YoungDiagram.ofPartition p4_31).colLen 2 = 1 :=
    colLen_eq_of_cells _ 2 1 (fun i hi => by rw [cells_p4_31]; interval_cases i; decide)
      (by rw [cells_p4_31]; decide)
  have hprod : ∏ c ∈ ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)),
      hookLength (YoungDiagram.ofPartition p4_31) c = 8 := by
    simp [Finset.prod_insert, hookLength, hr0, hr1, hc0, hc1, hc2]
  rw [hprod] at h; norm_num at h; omega

private theorem sytCount_p4_211 : sytCount (YoungDiagram.ofPartition p4_211) = 3 := by
  rw [← conj_p4_31, show YoungDiagram.ofPartition p4_31.conjugate = (YoungDiagram.ofPartition p4_31).transpose by
    simp [Nat.Partition.conjugate], sytCount_transpose, sytCount_p4_31]

private theorem sytCount_p4_22 : sytCount (YoungDiagram.ofPartition p4_22) = 2 := by
  have h := sytCount_mul_prod_hookLength (YoungDiagram.ofPartition p4_22)
  rw [YoungDiagram.card_ofPartition, cells_p4_22] at h
  have hr0 : (YoungDiagram.ofPartition p4_22).rowLen 0 = 2 :=
    rowLen_eq_of_cells _ 0 2 (fun j hj => by rw [cells_p4_22]; interval_cases j <;> decide)
      (by rw [cells_p4_22]; decide)
  have hr1 : (YoungDiagram.ofPartition p4_22).rowLen 1 = 2 :=
    rowLen_eq_of_cells _ 1 2 (fun j hj => by rw [cells_p4_22]; interval_cases j <;> decide)
      (by rw [cells_p4_22]; decide)
  have hc0 : (YoungDiagram.ofPartition p4_22).colLen 0 = 2 :=
    colLen_eq_of_cells _ 0 2 (fun i hi => by rw [cells_p4_22]; interval_cases i <;> decide)
      (by rw [cells_p4_22]; decide)
  have hc1 : (YoungDiagram.ofPartition p4_22).colLen 1 = 2 :=
    colLen_eq_of_cells _ 1 2 (fun i hi => by rw [cells_p4_22]; interval_cases i <;> decide)
      (by rw [cells_p4_22]; decide)
  have hprod : ∏ c ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)),
      hookLength (YoungDiagram.ofPartition p4_22) c = 12 := by
    simp [Finset.prod_insert, hookLength, hr0, hr1, hc0, hc1]
  rw [hprod] at h; norm_num at h; omega

private theorem partition_4_cases (ν : Nat.Partition 4) :
    ν = p4_4 ∨ ν = p4_31 ∨ ν = p4_22 ∨ ν = p4_211 ∨ ν = p4_1111 := by
  rcases ν with ⟨s, hpos, hsum⟩
  have hmem : ∀ a ∈ s, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := fun a ha => by
    have h1 : 0 < a := hpos ha
    have h2 : a ≤ 4 := by rw [← hsum]; exact Multiset.le_sum_of_mem ha
    omega
  have h1 : s = {4} ∨ s = {3, 1} ∨ s = {2, 2} ∨ s = {2, 1, 1} ∨ s = {1, 1, 1, 1} := by
    induction s using Multiset.induction_on with
    | empty => simp at hsum
    | cons a t _ =>
      have ha := hmem a (Multiset.mem_cons_self a t)
      have ht_sum : t.sum = 4 - a := by rw [Multiset.sum_cons] at hsum; omega
      have ht_pos : ∀ b ∈ t, 0 < b := fun b hb => hpos (Multiset.mem_cons_of_mem hb)
      rcases ha with rfl | rfl | rfl | rfl
      · induction t using Multiset.induction_on with
        | empty => simp at ht_sum
        | cons b u _ =>
          have hb_pos : 0 < b := ht_pos b (Multiset.mem_cons_self b u)
          have hb_le : b ≤ 3 := by
            have := Multiset.le_sum_of_mem (Multiset.mem_cons_self b u); omega
          have hu_sum : u.sum = 3 - b := by rw [Multiset.sum_cons] at ht_sum; omega
          have hu_pos : ∀ c ∈ u, 0 < c := fun c hc => ht_pos c (Multiset.mem_cons_of_mem hc)
          have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases hb_cases with rfl | rfl | rfl
          · induction u using Multiset.induction_on with
            | empty => simp at hu_sum
            | cons c v _ =>
              have hc_pos : 0 < c := hu_pos c (Multiset.mem_cons_self c v)
              have hc_le : c ≤ 2 := by
                have := Multiset.le_sum_of_mem (Multiset.mem_cons_self c v); omega
              have hv_sum : v.sum = 2 - c := by rw [Multiset.sum_cons] at hu_sum; omega
              have hv_pos : ∀ d ∈ v, 0 < d := fun d hd => hu_pos d (Multiset.mem_cons_of_mem hd)
              have hc_cases : c = 1 ∨ c = 2 := by omega
              rcases hc_cases with rfl | rfl
              · induction v using Multiset.induction_on with
                | empty => simp at hv_sum
                | cons d w _ =>
                  have hd_pos : 0 < d := hv_pos d (Multiset.mem_cons_self d w)
                  have hd_le : d ≤ 1 := by
                    have := Multiset.le_sum_of_mem (Multiset.mem_cons_self d w); omega
                  have hd : d = 1 := by omega
                  subst hd
                  have hw0 : w = 0 := by
                    rw [Multiset.sum_cons] at hv_sum
                    exact Multiset.eq_zero_of_forall_notMem fun x hx => by
                      have h1 := hv_pos x (Multiset.mem_cons_of_mem hx)
                      have h2 := Multiset.le_sum_of_mem hx
                      omega
                  subst hw0
                  right; right; right; right; decide
              · have hv0 : v = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
                  have h1 := hv_pos x hx; have h2 := Multiset.le_sum_of_mem hx; omega
                subst hv0
                right; right; right; left; decide
          · induction u using Multiset.induction_on with
            | empty => simp at hu_sum
            | cons c v _ =>
              have hc_pos : 0 < c := hu_pos c (Multiset.mem_cons_self c v)
              have hc_le : c ≤ 1 := by
                have := Multiset.le_sum_of_mem (Multiset.mem_cons_self c v); omega
              have hc : c = 1 := by omega
              subst hc
              have hv0 : v = 0 := by
                rw [Multiset.sum_cons] at hu_sum
                exact Multiset.eq_zero_of_forall_notMem fun x hx => by
                  have h1 := hu_pos x (Multiset.mem_cons_of_mem hx)
                  have h2 := Multiset.le_sum_of_mem hx; omega
              subst hv0
              right; right; right; left; decide
          · have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
              have h1 := hu_pos x hx; have h2 := Multiset.le_sum_of_mem hx; omega
            subst hu0
            right; left; decide
      · induction t using Multiset.induction_on with
        | empty => simp at ht_sum
        | cons b u _ =>
          have hb_pos : 0 < b := ht_pos b (Multiset.mem_cons_self b u)
          have hb_le : b ≤ 2 := by
            have := Multiset.le_sum_of_mem (Multiset.mem_cons_self b u); omega
          have hu_sum : u.sum = 2 - b := by rw [Multiset.sum_cons] at ht_sum; omega
          have hu_pos : ∀ c ∈ u, 0 < c := fun c hc => ht_pos c (Multiset.mem_cons_of_mem hc)
          have hb_cases : b = 1 ∨ b = 2 := by omega
          rcases hb_cases with rfl | rfl
          · induction u using Multiset.induction_on with
            | empty => simp at hu_sum
            | cons c v _ =>
              have hc_pos : 0 < c := hu_pos c (Multiset.mem_cons_self c v)
              have hc_le : c ≤ 1 := by
                have := Multiset.le_sum_of_mem (Multiset.mem_cons_self c v); omega
              have hc : c = 1 := by omega
              subst hc
              have hv0 : v = 0 := by
                rw [Multiset.sum_cons] at hu_sum
                exact Multiset.eq_zero_of_forall_notMem fun x hx => by
                  have h1 := hu_pos x (Multiset.mem_cons_of_mem hx)
                  have h2 := Multiset.le_sum_of_mem hx; omega
              subst hv0
              right; right; right; left; decide
          · have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
              have h1 := hu_pos x hx; have h2 := Multiset.le_sum_of_mem hx; omega
            subst hu0
            right; right; left; decide
      · induction t using Multiset.induction_on with
        | empty => simp at ht_sum
        | cons b u _ =>
          have hb_pos : 0 < b := ht_pos b (Multiset.mem_cons_self b u)
          have hb_le : b ≤ 1 := by
            have := Multiset.le_sum_of_mem (Multiset.mem_cons_self b u); omega
          have hb : b = 1 := by omega
          subst hb
          have hu0 : u = 0 := by
            rw [Multiset.sum_cons] at ht_sum
            exact Multiset.eq_zero_of_forall_notMem fun x hx => by
              have h1 := ht_pos x (Multiset.mem_cons_of_mem hx)
              have h2 := Multiset.le_sum_of_mem hx; omega
          subst hu0
          right; left; decide
      · have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
          have h1 := ht_pos x hx; have h2 := Multiset.le_sum_of_mem hx; omega
        subst ht0
        left; decide
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · left; apply Nat.Partition.ext; rfl
  · right; left; apply Nat.Partition.ext; rfl
  · right; right; left; apply Nat.Partition.ext; rfl
  · right; right; right; left; apply Nat.Partition.ext; rfl
  · right; right; right; right; apply Nat.Partition.ext; rfl

private theorem hswap22_entries :
    tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) p4_4 = 1 ∧
    tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) p4_31 = 0 ∧
    tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) p4_22 = -1 ∧
    tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) p4_211 = 0 ∧
    tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) p4_1111 = 0 := by
  have hbase : ∀ ν : Nat.Partition 4,
      tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) ν =
        (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
          (if IsHorizStrip (YoungDiagram.ofPartition p2_2) (YoungDiagram.ofPartition ν) 2 ∧
              IsHorizRemoval (YoungDiagram.ofPartition p2_2) {(0, 1)} ∧ 1 ≤ 2 then
            (horizStripFactor ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition p2_2).cells) (0, 1) - 1) / 2
          else 0) := fun ν => by
    simp [tableauColEntry, markedSwapScalar_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbase, sytCount_p4_4]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_4, cells_p2_2]
    rw [ite_eq_left (by decide)]
    have hX : ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (ℕ × ℕ)) \ {(0, 0), (0, 1)} = {(0, 2), (0, 3)} := by decide
    rw [hX, horizStripFactor, ite_eq_right (by decide), Finset.prod_pair (by decide)]
    simp only [cellCont]; norm_num
  · rw [hbase, sytCount_p4_31]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_31, cells_p2_2]
    rw [ite_eq_left (by decide)]
    have hX : ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)) \ {(0, 0), (0, 1)} = {(0, 2), (1, 0)} := by decide
    rw [hX, horizStripFactor, ite_eq_right (by decide), Finset.prod_pair (by decide)]
    simp only [cellCont]; norm_num
  · rw [hbase, sytCount_p4_22]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_22, cells_p2_2]
    rw [ite_eq_left (by decide)]
    have hX : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)) \ {(0, 0), (0, 1)} = {(1, 0), (1, 1)} := by decide
    rw [hX, horizStripFactor, ite_eq_left (by decide)]
    norm_num
  · rw [hbase, sytCount_p4_211]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_211, cells_p2_2]
    rw [ite_eq_right (by decide)]; norm_num
  · rw [hbase, sytCount_p4_1111]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_1111, cells_p2_2]
    rw [ite_eq_right (by decide)]; norm_num

private theorem hswap33_entries :
    tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) p4_4 = 1 ∧
    tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) p4_31 = -1 ∧
    tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) p4_22 = 0 ∧
    tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) p4_211 = 0 ∧
    tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) p4_1111 = 0 := by
  have hbase : ∀ ν : Nat.Partition 4,
      tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) ν =
        (sytCount (YoungDiagram.ofPartition ν) : ℚ) *
          (if IsHorizStrip (YoungDiagram.ofPartition p3_3) (YoungDiagram.ofPartition ν) 1 ∧
              IsHorizRemoval (YoungDiagram.ofPartition p3_3) {(0, 2)} ∧ 1 ≤ 1 then
            (horizStripFactor ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition p3_3).cells) (0, 2) - 1) / 1
          else 0) := fun ν => by
    simp [tableauColEntry, markedSwapScalar_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbase, sytCount_p4_4]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_4, cells_p3_3]
    rw [ite_eq_left (by decide)]
    have hX : ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (ℕ × ℕ)) \ {(0, 0), (0, 1), (0, 2)} = {(0, 3)} := by decide
    rw [hX, horizStripFactor, ite_eq_right (by decide), Finset.prod_singleton]
    simp only [cellCont]; norm_num
  · rw [hbase, sytCount_p4_31]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_31, cells_p3_3]
    rw [ite_eq_left (by decide)]
    have hX : ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)) \ {(0, 0), (0, 1), (0, 2)} = {(1, 0)} := by decide
    rw [hX, horizStripFactor, ite_eq_right (by decide), Finset.prod_singleton]
    simp only [cellCont]; norm_num
  · rw [hbase, sytCount_p4_22]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_22, cells_p3_3]
    rw [ite_eq_right (by decide)]; norm_num
  · rw [hbase, sytCount_p4_211]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_211, cells_p3_3]
    rw [ite_eq_right (by decide)]; norm_num
  · rw [hbase, sytCount_p4_1111]
    simp only [IsHorizStrip, IsHorizRemoval, cells_p4_1111, cells_p3_3]
    rw [ite_eq_right (by decide)]; norm_num

private theorem vswap22_eq_neg_hswap (ν : Nat.Partition 4) :
    tableauColEntry (TableauColumn.vertSwap 2 p2_2 {(0, 1)}) ν =
      -tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) ν.conjugate := by
  simp only [tableauColEntry, Finset.card_singleton, pow_one, neg_one_mul, mul_neg]
  have htr : YoungDiagram.ofPartition ν.conjugate = (YoungDiagram.ofPartition ν).transpose := by
    simp [Nat.Partition.conjugate]
  rw [htr, sytCount_transpose]

/-- End-to-end concrete smoke test (`n = 4`, `(2, 2)`): a single horizontal marked Pieri swap
column proves `Re I_{(2,2)}(A) ≤ Re I_{(4)}(A)` via `tableauExitStrong_sound`. -/
public theorem smokeTest_n4_22 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) :
    (normImmanant ⟨{2, 2}, by decide, by decide⟩ A).re ≤
      (normImmanant (Nat.Partition.indiscrete 4) A).re := by
  rw [indiscrete4_eq]
  let cert : TableauExitCert 4 := [(TableauColumn.horizSwap 2 p2_2 {(0, 1)}, 1)]
  have hval : TableauExitStrongValid p4_22 (fun ν => ν = p4_4) cert := by
    obtain ⟨e44, e31, e22, e211, e1111⟩ := hswap22_entries
    have hentry : ∀ ν : Nat.Partition 4,
        tableauCertEntry cert ν = tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) ν :=
      fun ν => by simp [cert, tableauCertEntry]
    refine ⟨?_, by rw [hentry, e22]; norm_num, ?_, ?_⟩
    · intro cw hcw
      have hcw' : cw = (TableauColumn.horizSwap 2 p2_2 {(0, 1)}, 1) := by simpa [cert] using hcw
      subst hcw'
      refine ⟨by norm_num, by simp only [TableauColumn.IsValid, IsHorizRemoval, cells_p2_2]; decide⟩
    · intro ν hne
      rw [hentry]
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rw [e44]; norm_num
      · rw [e31]
      · exact absurd rfl hne
      · rw [e211]
      · rw [e1111]
    · intro ν hne hpos
      rw [hentry] at hpos
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [e31] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact absurd rfl hne
      · rw [e211] at hpos; exact absurd hpos (lt_irrefl 0)
      · rw [e1111] at hpos; exact absurd hpos (lt_irrefl 0)
  obtain ⟨w, _, hwsum, hwsupp, hle⟩ := tableauExitStrong_sound hval
  have hA_le := hle A hA
  have hsum_eq : ∑ ν : Nat.Partition 4, w ν * (normImmanant ν A).re = (normImmanant p4_4 A).re := by
    have hw4 : w p4_4 = 1 := by
      rw [← hwsum, Finset.sum_eq_single p4_4]
      · intro ν _ hne; by_contra h0; exact hne (hwsupp ν h0)
      · simp
    rw [Finset.sum_eq_single p4_4]
    · rw [hw4, one_mul]
    · intro ν _ hne
      have : w ν = 0 := by by_contra h0; exact hne (hwsupp ν h0)
      rw [this, zero_mul]
    · simp
  rw [hsum_eq] at hA_le
  exact hA_le

/-- End-to-end concrete smoke test (`n = 4`, `(1, 1, 1, 1)`): combines a `vertSwap` column and a
`horizSwap` column to prove `Re I_{(1^4)}(A) ≤ Re I_{(4)}(A)` via `tableauExitStrong_sound`. -/
public theorem smokeTest_n4_1111 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) :
    (normImmanant ⟨{1, 1, 1, 1}, by decide, by decide⟩ A).re ≤
      (normImmanant (Nat.Partition.indiscrete 4) A).re := by
  rw [indiscrete4_eq]
  let cert : TableauExitCert 4 :=
    [(TableauColumn.vertSwap 2 p2_2 {(0, 1)}, 1), (TableauColumn.horizSwap 2 p2_2 {(0, 1)}, 1)]
  have hval : TableauExitStrongValid p4_1111 (fun ν => ν = p4_4) cert := by
    obtain ⟨e44, e31, e22, e211, e1111⟩ := hswap22_entries
    have hentry : ∀ ν : Nat.Partition 4,
        tableauCertEntry cert ν =
          -tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) ν.conjugate +
            tableauColEntry (TableauColumn.horizSwap 2 p2_2 {(0, 1)}) ν := fun ν => by
      simp [cert, tableauCertEntry, vswap22_eq_neg_hswap]
    have h44 : tableauCertEntry cert p4_4 = 1 := by rw [hentry, conj_p4_4, e1111, e44]; norm_num
    have h31 : tableauCertEntry cert p4_31 = 0 := by rw [hentry, conj_p4_31, e211, e31]; norm_num
    have h22 : tableauCertEntry cert p4_22 = 0 := by rw [hentry, conj_p4_22, e22]; norm_num
    have h211 : tableauCertEntry cert p4_211 = 0 := by rw [hentry, conj_p4_211, e31, e211]; norm_num
    have h1111 : tableauCertEntry cert p4_1111 = -1 := by rw [hentry, conj_p4_1111, e44, e1111]; norm_num
    refine ⟨?_, by rw [h1111]; norm_num, ?_, ?_⟩
    · intro cw hcw
      simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hcw
      rcases hcw with rfl | rfl
      · exact ⟨by norm_num, by simp only [TableauColumn.IsValid, IsHorizRemoval, cells_p2_2]; decide⟩
      · exact ⟨by norm_num, by simp only [TableauColumn.IsValid, IsHorizRemoval, cells_p2_2]; decide⟩
    · intro ν hne
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rw [h44]; norm_num
      · rw [h31]
      · rw [h22]
      · rw [h211]
      · exact absurd rfl hne
    · intro ν hne hpos
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [h31] at hpos; exact absurd hpos (lt_irrefl 0)
      · rw [h22] at hpos; exact absurd hpos (lt_irrefl 0)
      · rw [h211] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact absurd rfl hne
  obtain ⟨w, _, hwsum, hwsupp, hle⟩ := tableauExitStrong_sound hval
  have hA_le := hle A hA
  have hsum_eq : ∑ ν : Nat.Partition 4, w ν * (normImmanant ν A).re = (normImmanant p4_4 A).re := by
    have hw4 : w p4_4 = 1 := by
      rw [← hwsum, Finset.sum_eq_single p4_4]
      · intro ν _ hne; by_contra h0; exact hne (hwsupp ν h0)
      · simp
    rw [Finset.sum_eq_single p4_4]
    · rw [hw4, one_mul]
    · intro ν _ hne
      have : w ν = 0 := by by_contra h0; exact hne (hwsupp ν h0)
      rw [this, zero_mul]
    · simp
  rw [hsum_eq] at hA_le
  exact hA_le

/-- End-to-end concrete smoke test (`n = 4`, `(2, 1, 1)`): combines a `purePeel` column and a
`horizSwap` column to prove `Re I_{(2,1,1)}(A) ≤ Re I_{(4)}(A)` via `tableauExitStrong_sound`. -/
public theorem smokeTest_n4_211 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) :
    (normImmanant ⟨{2, 1, 1}, by decide, by decide⟩ A).re ≤
      (normImmanant (Nat.Partition.indiscrete 4) A).re := by
  rw [indiscrete4_eq]
  let cert : TableauExitCert 4 :=
    [(TableauColumn.purePeel 1 2 p4_211 p4_31, 1), (TableauColumn.horizSwap 1 p3_3 {(0, 2)}, 1)]
  have hval : TableauExitStrongValid p4_211 (fun ν => ν = p4_4) cert := by
    obtain ⟨e44, e31, e22, e211, e1111⟩ := hswap33_entries
    have hentry : ∀ ν : Nat.Partition 4,
        tableauCertEntry cert ν =
          ((if ν = p4_31 then (1 : ℚ) else 0) - (if ν = p4_211 then 1 else 0)) +
            tableauColEntry (TableauColumn.horizSwap 1 p3_3 {(0, 2)}) ν := fun ν => by
      simp [cert, tableauCertEntry, tableauColEntry]
    have h44 : tableauCertEntry cert p4_4 = 1 := by
      rw [hentry, e44, ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    have h31 : tableauCertEntry cert p4_31 = 0 := by
      rw [hentry, e31, ite_eq_left rfl, ite_eq_right (by decide)]; norm_num
    have h22 : tableauCertEntry cert p4_22 = 0 := by
      rw [hentry, e22, ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    have h211 : tableauCertEntry cert p4_211 = -1 := by
      rw [hentry, e211, ite_eq_right (by decide), ite_eq_left rfl]; norm_num
    have h1111 : tableauCertEntry cert p4_1111 = 0 := by
      rw [hentry, e1111, ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    refine ⟨?_, by rw [h211]; norm_num, ?_, ?_⟩
    · intro cw hcw
      simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hcw
      rcases hcw with rfl | rfl
      · have hcol : (YoungDiagram.ofPartition p4_211).colLen 0 = 3 :=
          colLen_eq_of_cells _ 0 3 (fun i hi => by rw [cells_p4_211]; interval_cases i <;> decide)
            (by rw [cells_p4_211]; decide)
        have hr0_211 : (YoungDiagram.ofPartition p4_211).rowLen 0 = 2 :=
          rowLen_eq_of_cells _ 0 2 (fun j hj => by rw [cells_p4_211]; interval_cases j <;> decide)
            (by rw [cells_p4_211]; decide)
        have hr1_211 : (YoungDiagram.ofPartition p4_211).rowLen 1 = 1 :=
          rowLen_eq_of_cells _ 1 1 (fun j hj => by rw [cells_p4_211]; interval_cases j; decide)
            (by rw [cells_p4_211]; decide)
        have hr2_211 : (YoungDiagram.ofPartition p4_211).rowLen 2 = 1 :=
          rowLen_eq_of_cells _ 2 1 (fun j hj => by rw [cells_p4_211]; interval_cases j; decide)
            (by rw [cells_p4_211]; decide)
        have hr0_31 : (YoungDiagram.ofPartition p4_31).rowLen 0 = 3 :=
          rowLen_eq_of_cells _ 0 3 (fun j hj => by rw [cells_p4_31]; interval_cases j <;> decide)
            (by rw [cells_p4_31]; decide)
        have hr1_31 : (YoungDiagram.ofPartition p4_31).rowLen 1 = 1 :=
          rowLen_eq_of_cells _ 1 1 (fun j hj => by rw [cells_p4_31]; interval_cases j; decide)
            (by rw [cells_p4_31]; decide)
        refine ⟨by norm_num, by omega, by omega, hcol, hr2_211, by simp [hr1_211], fun i => ?_⟩
        by_cases hi : i < 2
        · interval_cases i
          · simp [hr0_31, hr0_211]
          · simp [hr1_31, hr1_211]
        · have hzero : (YoungDiagram.ofPartition p4_31).rowLen i = 0 :=
            rowLen_eq_of_cells _ i 0 (fun j hj => by omega) (by
              rw [cells_p4_31]
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              omega)
          simp [hzero, show ¬(i < 1) by omega, show ¬(i < 2) by omega]
      · exact ⟨by norm_num, by simp only [TableauColumn.IsValid, IsHorizRemoval, cells_p3_3]; decide⟩
    · intro ν hne
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rw [h44]; norm_num
      · rw [h31]
      · rw [h22]
      · exact absurd rfl hne
      · rw [h1111]
    · intro ν hne hpos
      rcases partition_4_cases ν with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [h31] at hpos; exact absurd hpos (lt_irrefl 0)
      · rw [h22] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact absurd rfl hne
      · rw [h1111] at hpos; exact absurd hpos (lt_irrefl 0)
  obtain ⟨w, _, hwsum, hwsupp, hle⟩ := tableauExitStrong_sound hval
  have hA_le := hle A hA
  have hsum_eq : ∑ ν : Nat.Partition 4, w ν * (normImmanant ν A).re = (normImmanant p4_4 A).re := by
    have hw4 : w p4_4 = 1 := by
      rw [← hwsum, Finset.sum_eq_single p4_4]
      · intro ν _ hne; by_contra h0; exact hne (hwsupp ν h0)
      · simp
    rw [Finset.sum_eq_single p4_4]
    · rw [hw4, one_mul]
    · intro ν _ hne
      have : w ν = 0 := by by_contra h0; exact hne (hwsupp ν h0)
      rw [this, zero_mul]
    · simp
  rw [hsum_eq] at hA_le
  exact hA_le

end SmokeTest

end Durfee
end Lieb
