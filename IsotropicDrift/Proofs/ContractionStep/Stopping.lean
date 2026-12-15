/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The stop event and its separated-failure count (Section 10) -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The caps are positive, so the cap and the stop rule never ask for an empty family
(Section 3, `N_j = ⌈c_♯ m_{j+1}⌉`). -/
theorem capN_pos {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d) (S : ScaleParameters K α)
    (j : ℕ) : 0 < S.capN j := by
  have hm (i : ℕ) : 0 < S.mShifted i := by
    induction i with
    | zero => exact S.one_le_mBase
    | succ i ih =>
        rw [ScaleParameters.mShifted]
        exact Nat.ceil_pos.mpr (mul_pos
          (by linarith only [K.tau_pos S.one_lt_alpha]) (Nat.cast_pos.mpr ih))
  have hbound := (K.upsilon_bounds hd S.one_lt_alpha).1
  have hpos : 0 < (K.upsilon α : ℝ) * K.delta1 α * K.cSharp α :=
    (by positivity : (0 : ℝ) < 10 ^ 5 * 65 ^ d).trans_le hbound
  have hδ : 0 ≤ K.delta1 α := by
    unfold DimensionalConstants.delta1
    exact div_nonneg (K.tau_pos S.one_lt_alpha).le (by positivity)
  have hC : 0 < K.cSharp α :=
    pos_of_mul_pos_right hpos (mul_nonneg (Nat.cast_nonneg _) hδ)
  exact Nat.ceil_pos.mpr (mul_pos hC (Nat.cast_pos.mpr (hm (j + 1 + 2))))

/-- Each failure window seen by a tile fits inside its enlarged window.
This is the geometric containment used in Section 10. -/
theorem failure_window_subset_tile_window (p : ConstructionParams d) (n : ℕ)
    {x : PDE.Vec d} {w : Fin d → ℤ}
    (hw : latticePoint w ∈ cube x (2 * contrSide p n)) :
    cube (latticePoint w) (60 * p.S.r n) ⊆
      thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)) := by
  open Foundations.PoincareForms in
  let H := contrSide p n
  let r := p.S.r n
  have hH : 0 < H := by dsimp [H, contrSide, ScaleParameters.r]; positivity
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  rw [cube_eq_metric_ball _ (by positivity : 0 < 2 * H), Metric.mem_ball] at hw
  intro u hu
  rw [cube_eq_metric_ball _ (by positivity : 0 < 60 * r), Metric.mem_ball] at hu
  have hux : dist u x < H + 30 * r := by
    have ht := dist_triangle u (latticePoint w) x
    linarith only [ht, hw, hu]
  by_cases h : u ∈ cube x H
  · exact Or.inl h
  · have hd : H / 2 ≤ dist u x := by
      rwa [cube_eq_metric_ball _ hH, Metric.mem_ball, not_lt] at h
    obtain ⟨t, ht₁, ht₂⟩ := exists_between
      (show max 0 (dist u x - (H / 2 + 30 * r)) < H / 2 by
        apply max_lt <;> linarith only [hH, hux])
    have ht : 0 < t := (le_max_left _ _).trans_lt ht₁
    let a := t / dist u x
    have ha : 0 ≤ a := div_nonneg ht.le (le_of_lt (by linarith only [hd, hH]))
    have ha' : a ≤ 1 := (div_le_iff₀ (by linarith only [hd, hH])).mpr (by simpa only [one_mul] using ht₂.le.trans hd)
    have hD : dist u x ≠ 0 := (show 0 < dist u x by linarith only [hd, hH]).ne'
    have haD : a * dist u x = t := div_mul_cancel₀ _ hD
    let y := x + a • (u - x)
    right
    refine ⟨y, ?_, ?_⟩
    · rw [cube_eq_metric_ball _ hH, Metric.mem_ball, dist_eq_norm]
      change ‖(x + a • (u - x)) - x‖ < H / 2
      rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, ← dist_eq_norm, haD]
    · rw [dist_eq_norm]
      have heq : u - y = (1 - a) • (u - x) := by dsimp only [y]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha'),
        ← dist_eq_norm, sub_mul, one_mul, haD]
      linarith only [(le_max_right 0 (dist u x - (H / 2 + 30 * r))).trans_lt ht₁]

/-- The stop rule is measurable in any sigma-algebra that sees the failure
events on the doubled tile. -/
theorem measurableSet_isStopped {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {Gn : (Fin d → ℤ) → Realization d → Prop} {x : PDE.Vec d}
    {M : MeasurableSpace (RealSpace d p.Lam)}
    (hF : ∀ w : Fin d → ℤ, latticePoint w ∈ cube x (2 * contrSide p n) →
      MeasurableSet[M] {ω : RealSpace d p.Lam | failure p run n Gn w ω.val}) :
    MeasurableSet[M] {ω : RealSpace d p.Lam | IsStopped p run n Gn x ω.val} := by
  classical
  let Good (W : Finset (Fin d → ℤ)) : Prop :=
    W.card = p.S.capN (n + 8) ∧
      (∀ w ∈ W, latticePoint w ∈ cube x (2 * contrSide p n)) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 65 * p.S.r n ≤ dist (latticePoint w) (latticePoint w')
  let A (W : Finset (Fin d → ℤ)) : Set (RealSpace d p.Lam) :=
    if Good W then ⋂ w ∈ W, {ω | failure p run n Gn w ω.val} else ∅
  have heq : {ω : RealSpace d p.Lam | IsStopped p run n Gn x ω.val} = ⋃ W, A W := by
    ext ω
    simp only [A, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨W, hc, hm, hs, hf⟩
      refine ⟨W, ?_⟩
      rw [ite_eq_left (show Good W from ⟨hc, hm, hs⟩), mem_iInter]
      intro w
      exact mem_iInter.mpr (hf w)
    · rintro ⟨W, hW⟩
      split at hW
      · rename_i h
        exact ⟨W, h.1, h.2.1, h.2.2, fun w hw => mem_iInter.mp (mem_iInter.mp hW w) hw⟩
      · exact (notMem_empty _ hW).elim
  let inst : MeasurableSpace (RealSpace d p.Lam) := M
  rw [heq]
  apply MeasurableSet.iUnion
  intro W
  unfold A
  split
  · rename_i h
    exact W.measurableSet_biInter fun w hw => hF w (h.2.1 w hw)
  · exact MeasurableSet.empty

/-- A stopped tile contributes at least one subset to the count of Section 14.
The stop rule has the larger separation threshold of 65 rather than 64. -/
theorem one_le_sepFailureCount_of_isStopped {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {n : ℕ} {x : PDE.Vec d} {ω : Realization d}
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w : Fin d → ℤ, latticePoint w ∈ cube x (2 * contrSide p n) → w ∈ A)
    (h : IsStopped p run n (good p kit run n) x ω) :
    1 ≤ sepFailureCount p kit run n (p.S.capN (n + 8)) A ω := by
  classical
  obtain ⟨W, hcard, hmem, hsep, hfail⟩ := h
  have hr : 0 ≤ p.S.r n := by unfold ScaleParameters.r; positivity
  apply Finset.card_pos.mpr
  exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨fun w hw => hA w (hmem w hw), hcard⟩, fun w hw w' hw' hne =>
      (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 65) hr).trans
        (hsep w hw w' hw' hne), hfail⟩⟩

/-- The probability of stopping is bounded by the expectation of the
separated-failure count, as used in Section 10. -/
theorem measure_isStopped_le_lintegral_count {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {n : ℕ} {x : PDE.Vec d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w : Fin d → ℤ, latticePoint w ∈ cube x (2 * contrSide p n) → w ∈ A)
    (hX : AEMeasurable (fun ω =>
      (sepFailureCount p kit run n (p.S.capN (n + 8)) A (X ω) : ℝ≥0∞)) P) :
    P {ω | IsStopped p run n (good p kit run n) x (X ω)} ≤
      ∫⁻ ω, (sepFailureCount p kit run n (p.S.capN (n + 8)) A (X ω) : ℝ≥0∞) ∂P :=
  meas_le_lintegral₀ hX fun _ h => by
    exact_mod_cast one_le_sepFailureCount_of_isStopped A hA h

end IsotropicDrift.Construction
