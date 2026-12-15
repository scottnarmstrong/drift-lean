/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Tree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Comparison records and their weights (Section 14)

A comparison record of the top level `I = k + 1` lists a top cube `Q_top`, given by the index of
its centre in the grid of level `k = I - 1` and by `M` with side `(2M+1) r_{I-1}`, then the two
legs of `Q_top` and, level by level, the two legs of every cube. The top cubes allowed by Step 2
form a finite set `T`. The records are countable, a record fixes every set `𝒬_i`, and the weights
`ν` satisfy `∑_Π ν(Π) ≤ #T`; for the top cubes of Step 2, `#T ≤ (3 r_b)^{d+1}`.
-/

public section

open Finset
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {d : ℕ}

/-- The comparison records of top level `k + 1` with top cubes in `T`. -/
abbrev Mom7Record (L : ℕ → ℕ) (k : ℕ) (T : Finset ((Fin d → ℤ) × ℕ)) : Type :=
  Σ top : T, Σ f : (Fin 2 → Mom7ValidLeg top.1.1 (2 * top.1.2 + 1)),
    Mom7Tree L k (mom7Kids {top.1.1} fun _ a => (f a).1)

variable {L : ℕ → ℕ} {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)}

/-- The set `𝒬_i` of the record; `𝒬_{k+1} = {Q_top}`, listed by the centre index of `Q_top`. -/
@[expose] def mom7Cubes (rec : Mom7Record L k T) (i : ℕ) : Finset (Fin d → ℤ) :=
  if i = k + 1 then {rec.1.1.1} else mom7TreeCells L k _ rec.2.2 i

/-- The ratio `L_U` of the cubes of level `i ≥ 1`. -/
@[expose] def mom7Ratio (rec : Mom7Record L k T) (i : ℕ) : ℕ :=
  if i = k + 1 then 2 * rec.1.1.2 + 1 else L (i - 1)

/-- The centre of the cube `U` of level `i ≥ 1` in the grid of level `i - 1`. -/
@[expose] def mom7CubeCenter (rec : Mom7Record L k T) (i : ℕ) (U : Fin d → ℤ) : Fin d → ℤ :=
  if i = k + 1 then rec.1.1.1 else fun j => (L (i - 1) : ℤ) * U j

/-- The leg `a` of the cube `U` of level `i`. -/
@[expose] def mom7Leg (rec : Mom7Record L k T) (i : ℕ) (U : Fin d → ℤ) (a : Fin 2) :
    Mom7Leg d :=
  if i = k + 1 then (rec.2.1 a).1 else mom7TreeLeg L k _ rec.2.2 i U a

/-- The weight `ν(Π)`: the product of the weights of all legs (Section 14). -/
@[expose] noncomputable def mom7Nu (rec : Mom7Record L k T) : ℝ :=
  ∏ i ∈ Icc 1 (k + 1), ∏ U ∈ mom7Cubes rec i, ∏ a,
    mom7LegWeight (mom7Ratio rec i) (mom7Leg rec i U a)

/-- The total number of cubes `∑_{i=0}^I n_i`, `n_i = |𝒬_i|`. -/
@[expose] def mom7Count (rec : Mom7Record L k T) : ℕ :=
  ∑ i ∈ range (k + 2), (mom7Cubes rec i).card

/-- The number `N_leg` of cells on all legs, counted with multiplicity. -/
@[expose] def mom7LegTotal (rec : Mom7Record L k T) : ℕ :=
  ∑ i ∈ Icc 1 (k + 1), ∑ U ∈ mom7Cubes rec i, ∑ a, mom7LegLength (mom7Leg rec i U a)

/-- `𝒬_I = {Q_top}`. -/
theorem mom7_cubes_top (rec : Mom7Record L k T) : mom7Cubes rec (k + 1) = {rec.1.1.1} :=
  ite_eq_left rfl

/-- Below the top the sets of the record are those of its tree. -/
theorem mom7_cubes_of_lt (rec : Mom7Record L k T) {i : ℕ} (h : i < k + 1) :
    mom7Cubes rec i = mom7TreeCells L k _ rec.2.2 i :=
  ite_eq_right h.ne

/-- **A record fixes every `𝒬_i`**: the cubes of level `i < I` are the cells of the legs of the
cubes of level `i + 1`. -/
theorem mom7_cubes_children (rec : Mom7Record L k T) {i : ℕ} (hi : i < k + 1) :
    mom7Cubes rec i = (mom7Cubes rec (i + 1)).biUnion fun U =>
      univ.biUnion fun a => (mom7LegCells (mom7Leg rec (i + 1) U a)).toFinset := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · have h1 : i + 1 ≠ k + 1 := by omega
    rw [mom7_cubes_of_lt rec hi, mom7_cubes_of_lt rec (Nat.succ_lt_succ h)]
    simp only [mom7Leg, ite_eq_right h1]
    exact mom7_treeCells_children L k _ rec.2.2 i h
  · rw [mom7_cubes_of_lt rec hi, mom7_cubes_top, mom7_treeCells_top, singleton_biUnion]
    simp only [mom7Leg, ite_true, mom7Kids]
    ext y
    simp only [mem_biUnion, mem_attach, true_and, mem_univ]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨_, mem_singleton_self _⟩, h⟩⟩

/-- Every leg of a cube of level `1 ≤ i ≤ I` is a leg of that cube: first cell in `2.6U`, all
cells in `2.5U`. -/
theorem mom7_leg_valid (rec : Mom7Record L k T) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k + 1)
    {U : Fin d → ℤ} (hU : U ∈ mom7Cubes rec i) (a : Fin 2) :
    Mom7LegValid (mom7CubeCenter rec i U) (mom7Ratio rec i) (mom7Leg rec i U a) := by
  unfold mom7CubeCenter mom7Ratio mom7Leg
  by_cases h : i = k + 1
  · simp only [ite_eq_left h]
    exact (rec.2.1 a).2
  · simp only [ite_eq_right h]
    rw [mom7_cubes_of_lt rec (lt_of_le_of_ne hi h)] at hU
    exact mom7_treeLeg_valid L k _ rec.2.2 i h1 U hU a

/-- The ratios are positive. -/
theorem mom7_ratio_pos (rec : Mom7Record L k T) (hL : ∀ j < k, 1 ≤ L j) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ k + 1) : 1 ≤ mom7Ratio rec i := by
  unfold mom7Ratio
  split
  · omega
  · exact hL _ (by omega)

/-- `ν(Π)` is the weight of the two top legs times the weight of the tree. -/
theorem mom7_nu_eq (rec : Mom7Record L k T) :
    mom7Nu rec = (∏ a, mom7LegWeight (2 * rec.1.1.2 + 1) (rec.2.1 a).1) *
      mom7TreeWeight L k _ rec.2.2 := by
  rw [mom7Nu, prod_Icc_succ_top (Nat.le_add_left 1 k), mul_comm,
    mom7_treeWeight_eq_prod]
  congr 1
  · rw [mom7_cubes_top, prod_singleton]
    exact prod_congr rfl fun a _ => by simp only [mom7Ratio, mom7Leg, ite_true]
  · refine prod_congr rfl fun i hi => ?_
    have h : i ≠ k + 1 := by
      have := (Finset.mem_Icc.1 hi).2
      omega
    rw [mom7_cubes_of_lt rec (lt_of_le_of_ne ((Finset.mem_Icc.1 hi).2.trans k.le_succ) h)]
    simp only [mom7Ratio, mom7Leg, ite_eq_right h]

/-- Record weights are positive. -/
theorem mom7_nu_pos (rec : Mom7Record L k T) (hL : ∀ j < k, 1 ≤ L j) : 0 < mom7Nu rec :=
  prod_pos fun _ hi => prod_pos fun _ _ => prod_pos fun _ _ =>
    mom7_legWeight_pos (mom7_ratio_pos rec hL (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2) _

/-- The record weights sum to at most the number of top cubes. -/
theorem mom7_nu_tsum_le_card (hL : ∀ j < k, 1 ≤ L j) :
    ∑' rec : Mom7Record L k T, ENNReal.ofReal (mom7Nu rec) ≤ (T.card : ℝ≥0∞) := by
  have h (top : T) : ∑' x : (Σ f : (Fin 2 → Mom7ValidLeg top.1.1 (2 * top.1.2 + 1)),
      Mom7Tree L k (mom7Kids {top.1.1} fun _ a => (f a).1)),
      ENNReal.ofReal (mom7Nu (L := L) (T := T) ⟨top, x⟩) ≤ 1 := by
    have hM : 1 ≤ 2 * top.1.2 + 1 := by omega
    have h0 (f : Fin 2 → Mom7ValidLeg top.1.1 (2 * top.1.2 + 1)) :
        0 ≤ ∏ a, mom7LegWeight (2 * top.1.2 + 1) (f a).1 :=
      prod_nonneg fun _ _ => (mom7_legWeight_pos hM _).le
    simp_rw [mom7_nu_eq]
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum (g := fun f : Fin 2 → Mom7ValidLeg top.1.1 (2 * top.1.2 + 1) =>
      ENNReal.ofReal (mom7LegWeight (2 * top.1.2 + 1) (f 0).1) *
        ENNReal.ofReal (mom7LegWeight (2 * top.1.2 + 1) (f 1).1)) fun f => ?_).trans ?_
    · dsimp only
      simp_rw [ENNReal.ofReal_mul (h0 f)]
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (mom7_treeWeight_tsum_le L k _ hL) bot_le).trans_eq ?_
      rw [mul_one, Fin.prod_univ_two, ENNReal.ofReal_mul (mom7_legWeight_pos hM _).le]
    · rw [← (finTwoArrowEquiv _).symm.tsum_eq, ENNReal.tsum_prod']
      simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact (mul_le_mul' (mom7_legWeight_tsum_le _ hM) (mom7_legWeight_tsum_le _ hM)).trans_eq
        (mul_one 1)
  rw [ENNReal.tsum_sigma', tsum_fintype]
  refine (sum_le_sum fun top _ => h top).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

/-- The top cubes of Step 2: centre `h c` with `h = r_{h_*}` within `4R` of `z` (`R = r_b`), and
odd side ratio `2M + 1` between `lo = 10⁴√d` and `ℓ = L_{h_*}`. -/
@[expose] noncomputable def mom7TopSet (z : Fin d → ℝ) (h R lo : ℝ) (ℓ : ℕ) :
    Finset ((Fin d → ℤ) × ℕ) :=
  (Fintype.piFinset fun j => Finset.Icc ⌈(z j - 4 * R) / h⌉ ⌊(z j + 4 * R) / h⌋) ×ˢ
    ((range ℓ).filter fun M : ℕ => lo ≤ 2 * (M : ℝ) + 1 ∧ 2 * M + 1 ≤ ℓ)

/-- Membership in the set of top cubes. -/
theorem mom7_mem_topSet {z : Fin d → ℝ} {h R lo : ℝ} (hh : 0 < h) {ℓ M : ℕ}
    {c : Fin d → ℤ} : (c, M) ∈ mom7TopSet z h R lo ℓ ↔
      (∀ j, |h * (c j : ℝ) - z j| ≤ 4 * R) ∧ lo ≤ 2 * (M : ℝ) + 1 ∧ 2 * M + 1 ≤ ℓ := by
  have hc (j : Fin d) : c j ∈ Finset.Icc ⌈(z j - 4 * R) / h⌉ ⌊(z j + 4 * R) / h⌋ ↔
      |h * (c j : ℝ) - z j| ≤ 4 * R := by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh, abs_le,
      mul_comm h]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
  simp only [mom7TopSet, mem_product, Fintype.mem_piFinset, hc, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, _, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h2, h3⟩

/-- There are at most `(3R)^{d+1}` top cubes. -/
theorem mom7_card_topSet {z : Fin d → ℝ} {h R lo : ℝ} {ℓ : ℕ} (hh : 3 ≤ h) (hR : 3 ≤ R)
    (hℓ : (ℓ : ℝ) ≤ 3 * R) : ((mom7TopSet z h R lo ℓ).card : ℝ) ≤ (3 * R) ^ (d + 1) := by
  have hh0 : 0 < h := by linarith only [hh]
  have hc (j : Fin d) :
      ((Finset.Icc ⌈(z j - 4 * R) / h⌉ ⌊(z j + 4 * R) / h⌋).card : ℝ) ≤ 3 * R := by
    set a := ⌈(z j - 4 * R) / h⌉ with ha
    set b := ⌊(z j + 4 * R) / h⌋ with hb
    rw [Int.card_Icc]
    rcases le_total (b + 1 - a) 0 with h0 | h0
    · rw [Int.toNat_eq_zero.2 h0, Nat.cast_zero]
      linarith only [hR]
    have h1 : (((b + 1 - a).toNat : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
      have := Int.toNat_of_nonneg h0
      exact_mod_cast this
    have h2 : (z j - 4 * R) / h ≤ a := Int.le_ceil _
    have h3 : (b : ℝ) ≤ (z j + 4 * R) / h := Int.floor_le _
    have h4 : (z j + 4 * R) / h - (z j - 4 * R) / h = 8 * R / h := by ring
    have h5 : 8 * R / h ≤ 8 * R / 3 :=
      div_le_div_of_nonneg_left (by linarith only [hR]) (by norm_num) hh
    rw [h1]
    linarith only [h2, h3, h4, h5, hR]
  have hM : (((range ℓ).filter fun M : ℕ => lo ≤ 2 * (M : ℝ) + 1 ∧ 2 * M + 1 ≤ ℓ).card : ℝ) ≤
      3 * R := by
    refine le_trans ?_ hℓ
    exact_mod_cast (card_filter_le _ _).trans (card_range ℓ).le
  rw [mom7TopSet, card_product, Nat.cast_mul, Fintype.card_piFinset, Nat.cast_prod, pow_succ]
  refine mul_le_mul ?_ hM (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hR]) _)
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => hc j).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

/-- **`∑_Π ν(Π) ≤ (3 r_b)^{d+1}`** (Section 14), with `h = r_{h_*}`, `R = r_b`
and `ℓ = L_{h_*}`. -/
theorem mom7_nu_tsum_le {L : ℕ → ℕ} {k : ℕ} {z : Fin d → ℝ} {h R lo : ℝ} {ℓ : ℕ}
    (hL : ∀ j < k, 1 ≤ L j) (hh : 3 ≤ h) (hR : 3 ≤ R) (hℓ : (ℓ : ℝ) ≤ 3 * R) :
    ∑' rec : Mom7Record L k (mom7TopSet z h R lo ℓ), ENNReal.ofReal (mom7Nu rec) ≤
      ENNReal.ofReal ((3 * R) ^ (d + 1)) := by
  refine (mom7_nu_tsum_le_card hL).trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (mom7_card_topSet hh hR hℓ)

/-- The first inequality of e.mom.count: `∑_{i=0}^I n_i ≤ 1 + N_leg`. -/
theorem mom7_count_le_legTotal (rec : Mom7Record L k T) :
    mom7Count rec ≤ 1 + mom7LegTotal rec := by
  have hstep (i : ℕ) (hi : i ∈ range (k + 1)) : (mom7Cubes rec i).card ≤
      ∑ U ∈ mom7Cubes rec (i + 1), ∑ a, mom7LegLength (mom7Leg rec (i + 1) U a) := by
    rw [mom7_cubes_children rec (mem_range.1 hi)]
    refine card_biUnion_le.trans (sum_le_sum fun U _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
    exact (List.toFinset_card_le _).trans (mom7_length_legCells _).le
  have h : mom7LegTotal rec = ∑ i ∈ range (k + 1),
      ∑ U ∈ mom7Cubes rec (i + 1), ∑ a, mom7LegLength (mom7Leg rec (i + 1) U a) := by
    rw [mom7LegTotal, range_eq_Ico, sum_Ico_add'
      (fun i => ∑ U ∈ mom7Cubes rec i, ∑ a, mom7LegLength (mom7Leg rec i U a))]
    rfl
  rw [mom7Count, sum_range_succ, mom7_cubes_top, card_singleton, h, add_comm]
  exact Nat.add_le_add_left (sum_le_sum hstep) 1

end IsotropicDrift.Moments7

end
