/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughGradient.Algebra

/-!
# Extension of the adjoint coefficient

The coefficient in Section 13, is the transpose on the
core exterior and the identity elsewhere. Both the global ellipticity
and the uniform bounds off the collapsed balls pass to the extension.
-/

public section

open PDE MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift RoughGradient

variable {d : ℕ} {B W Ω : Set (Vec d)} {a : CoeffField d} {κ M : ℝ}

private theorem quadratic_transpose (A : Mat d) (v : Vec d) :
    vecDot v (matVecMul A.transpose v) = vecDot v (matVecMul A v) := by
  simpa only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct] using
    Matrix.dotProduct_transpose_mulVec A v v

private theorem matrix_one_vec (v : Vec d) : matVecMul (1 : Mat d) v = v := by
  classical
  change (1 : Mat d).mulVec v = v
  exact Matrix.one_mulVec v

/-- Transposition preserves the original two coefficient bounds. -/
theorem isBoundedCoercive_transpose (ha : IsBoundedCoercive a W κ M) :
    IsBoundedCoercive (fun x => (a x).transpose) W κ M where
  meas i j := ha.meas j i
  bound_nonneg := ha.bound_nonneg
  bound := ha.bound.mono fun _ hx => vecEuclideanNorm_matVecMul_transpose_le ha.bound_nonneg hx
  coercive := ha.coercive.mono fun x hx v => (quadratic_transpose (a x) v).symm ▸ hx v

open Classical in
/-- The extension from Section 13, equal to the adjoint coefficient
on the core exterior and the identity elsewhere. -/
@[expose] noncomputable def extendAdjointCoefficient (Ω : Set (Vec d)) (a : CoeffField d) :
    CoeffField d :=
  Ω.piecewise (fun x => (a x).transpose) (fun _ => 1)

open Classical in
/-- The extension has its prescribed adjoint value on the core exterior. -/
theorem extendAdjointCoefficient_of_mem {x : Vec d} (hx : x ∈ Ω) :
    extendAdjointCoefficient Ω a x = (a x).transpose := by
  unfold extendAdjointCoefficient
  rw [piecewise_eq_of_mem Ω _ _ hx]

/-- Identity extension of the transpose (Section 13). -/
theorem isBoundedCoercive_piecewise_transpose (hΩ : MeasurableSet Ω) (hΩW : Ω ⊆ W)
    (hΩB : Ω ⊆ B) (ha : IsBoundedCoercive a W κ M) :
    IsBoundedCoercive (extendAdjointCoefficient Ω a)
      B (min κ 1) (max M 1) := by
  classical
  unfold extendAdjointCoefficient
  have ha' := isBoundedCoercive_transpose ha
  have hmeasure : (volumeOn B).restrict Ω = volume.restrict Ω := by
    unfold volumeOn
    rw [Measure.restrict_restrict hΩ, inter_eq_left.mpr hΩB]
  have hmono := Measure.restrict_mono_set volume hΩW
  refine ⟨?_, zero_le_one.trans (le_max_right _ _), ?_, ?_⟩
  · intro i j
    let b : Vec d → ℝ := fun x => (a x).transpose i j - (1 : Mat d) i j
    have hb : AEStronglyMeasurable b ((volumeOn B).restrict Ω) := by
      rw [hmeasure]
      exact ((ha'.meas i j).mono_measure hmono).sub aestronglyMeasurable_const
    have hi := (aestronglyMeasurable_indicator_iff hΩ).mpr hb
    have he : (fun x => (Ω.piecewise (fun y => (a y).transpose) (fun _ => 1) x) i j) =
        (fun x => Ω.indicator b x + (1 : Mat d) i j) := by
      funext x
      by_cases hx : x ∈ Ω
      · rw [piecewise_eq_of_mem Ω _ _ hx, indicator_of_mem hx]
        dsimp [b]
        exact (sub_add_cancel _ _).symm
      · rw [piecewise_eq_of_notMem Ω _ _ hx, indicator_of_notMem hx, zero_add]
    rw [he]
    exact hi.add aestronglyMeasurable_const
  · have hb := ae_mono hmono ha'.bound
    rw [← hmeasure] at hb
    have hcond := (ae_restrict_iff' hΩ).mp hb
    filter_upwards [hcond] with x hx v
    by_cases hxΩ : x ∈ Ω
    · rw [piecewise_eq_of_mem Ω _ _ hxΩ]
      exact (hx hxΩ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg v))
    · rw [piecewise_eq_of_notMem Ω _ _ hxΩ, matrix_one_vec]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right M 1) (vecEuclideanNorm_nonneg v)
  · have hc := ae_mono hmono ha'.coercive
    rw [← hmeasure] at hc
    have hcond := (ae_restrict_iff' hΩ).mp hc
    filter_upwards [hcond] with x hx v
    by_cases hxΩ : x ∈ Ω
    · rw [piecewise_eq_of_mem Ω _ _ hxΩ]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (vecNormSq_nonneg v)).trans (hx hxΩ v)
    · rw [piecewise_eq_of_notMem Ω _ _ hxΩ, matrix_one_vec]
      simpa only [one_mul, vecNormSq] using
        mul_le_mul_of_nonneg_right (min_le_right κ 1) (vecNormSq_nonneg v)

/-- The sharp bounds used in the conductor energy are preserved off the
collapsed balls under transposition and extension (Section 13). -/
theorem piecewise_transpose_bounds_off {S : Set (Vec d)}
    (hΩ : MeasurableSet Ω) (hΩW : Ω ⊆ W) (hΩB : Ω ⊆ B)
    (hsharp : ∀ᵐ x ∂volumeOn W, x ∉ S → ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a x) v) ∧
      vecEuclideanNorm (matVecMul (a x) v) ≤ 2 * vecEuclideanNorm v) :
    ∀ᵐ x ∂volumeOn B, x ∉ S → ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤
        vecDot v (matVecMul (extendAdjointCoefficient Ω a x) v) ∧
      vecEuclideanNorm (matVecMul (extendAdjointCoefficient Ω a x) v) ≤
        2 * vecEuclideanNorm v := by
  classical
  unfold extendAdjointCoefficient
  have hmeasure : (volumeOn B).restrict Ω = volume.restrict Ω := by
    unfold volumeOn
    rw [Measure.restrict_restrict hΩ, inter_eq_left.mpr hΩB]
  have h := ae_mono (Measure.restrict_mono_set volume hΩW) hsharp
  rw [← hmeasure] at h
  have hcond := (ae_restrict_iff' hΩ).mp h
  filter_upwards [hcond] with x hx hS v
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω _ _ hxΩ]
    exact ⟨(quadratic_transpose (a x) v).symm ▸ (hx hxΩ hS v).1,
      vecEuclideanNorm_matVecMul_transpose_le (by norm_num) (fun w => (hx hxΩ hS w).2) v⟩
  · rw [piecewise_eq_of_notMem Ω _ _ hxΩ, matrix_one_vec]
    exact ⟨by linarith only [vecNormSq_nonneg v, show vecDot v v = vecNormSq v from rfl],
      by linarith only [vecEuclideanNorm_nonneg v]⟩

end IsotropicDrift.Foundations.UnitCore
