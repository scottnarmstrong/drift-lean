/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.KitNotation

/-!
# The annulus term of the new residual (Section 11)

`|Σ_i ∫ (𝐕 - 𝐕(p_i)) · 𝐰_i| ≤ K b_* Σ_i ‖𝐰_i‖_{L¹}` when `|𝐕(y) - 𝐕(p_i)| ≤ K b_*` on the support
`A_i⁺` of `𝐰_i`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The annulus term** (Section 11). -/
theorem newres_annulus_term (t : Finset (Label d)) (V : Vec d → Vec d)
    (w : Label d → Vec d → Vec d) (U : Set (Vec d)) {M : ℝ} (hM : 0 ≤ M) {B : ℝ≥0∞}
    (hB : B ≠ ⊤)
    (hVlip : ∀ i ∈ t, ∀ y ∈ clearAplus i.center i.radius, vecEuclideanNorm (V y - V i.center) ≤ M)
    (hsupp : ∀ i ∈ t, ∀ᵐ y ∂volume, y ∉ clearAplus i.center i.radius → w i y = 0)
    (hwm : ∀ i ∈ t, AEStronglyMeasurable (w i) volume)
    (hL1 : ∑ i ∈ t, ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (w i y)) ≤ B) :
    |∑ i ∈ t, ∫ y in U, vecDot (V y - V i.center) (w i y)| ≤ M * B.toReal := by
  have hfin : ∀ i ∈ t, ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (w i y)) ≠ ⊤ := by
    intro i hi
    refine ne_top_of_le_ne_top hB (le_trans ?_ hL1)
    exact Finset.single_le_sum (f := fun i => ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (w i y)))
      (fun _ _ => zero_le) hi
  have hint : ∀ i ∈ t, Integrable (fun y => vecEuclideanNorm (w i y)) volume := by
    intro i hi
    refine ⟨(continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hwm i hi)), ?_⟩
    have := hfin i hi
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)]
    exact lt_top_iff_ne_top.mpr this
  have hper : ∀ i ∈ t, |∫ y in U, vecDot (V y - V i.center) (w i y)| ≤
      M * (∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (w i y))).toReal := by
    intro i hi
    rw [← Real.norm_eq_abs]
    have hbd : Integrable (fun y => M * vecEuclideanNorm (w i y)) (volume.restrict U) :=
      ((hint i hi).const_mul M).restrict
    refine (norm_integral_le_of_norm_le hbd ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (hsupp i hi)] with y hy
      by_cases hyA : y ∈ clearAplus i.center i.radius
      · rw [Real.norm_eq_abs]
        refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hVlip i hi y hyA) (vecEuclideanNorm_nonneg _)
      · rw [hy hyA]
        simp [vecDot, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hM
      calc ∫ y in U, vecEuclideanNorm (w i y) ≤ ∫ y, vecEuclideanNorm (w i y) :=
            setIntegral_le_integral (hint i hi) (Filter.Eventually.of_forall fun _ =>
              vecEuclideanNorm_nonneg _)
        _ = (∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (w i y))).toReal :=
            integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
              vecEuclideanNorm_nonneg _) (hint i hi).aestronglyMeasurable
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono hB hL1

end IsotropicDrift.Construction

end
