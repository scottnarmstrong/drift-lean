/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.CenteredSobolevTemplates
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Centered Sobolev–Poincaré for non-critical exponent pairs

Section 8 (`p.clearing`, tools): for `1 < r ≤ 2` and `t` with `1/r - 1/d ≤ 1/t` the centered estimate
`‖u - c‖_{𝕃^t} ≤ C b ‖∇u‖_{𝕃^r}` on a ball or round shell of size `b`. The critical estimate has
`t = r* = d r/(d - r)` and needs `r < d`; the other pairs follow by the monotonicity of normalized
norms in the exponent, and for `d = 2`, `r = 2` through a smaller auxiliary exponent.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

/-- Raising the target exponent and lowering the source exponent only weakens the estimate. -/
theorem CenteredSobolev.of_exponent_le {W : Set (Vec d)} {r₁ r t₁ t K : ℝ≥0∞}
    (h : CenteredSobolev W r₁ t₁ K) (hr : r₁ ≤ r) (ht : t ≤ t₁) (hpos : 0 < volume W)
    (hfin : volume W < ∞) : CenteredSobolev W r t K := fun u => by
  have : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hfin.ne
  have : IsProbabilityMeasure (normalizedVolumeOn W) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos hfin
  let u₁ : W1pFunction W r₁ :=
    ⟨u.toFun, u.grad, u.memLp.mono_exponent hr, fun i => (u.gradMemLp i).mono_exponent hr,
      u.hasWeakGradient⟩
  obtain ⟨c, hc⟩ := h u₁
  refine ⟨c, ?_⟩
  have hm : AEStronglyMeasurable (fun x => u.toFun x - c) (normalizedVolumeOn W) :=
    aesm_normalized (u.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hg : AEStronglyMeasurable (fun x => vecEuclideanNorm (u.grad x)) (normalizedVolumeOn W) :=
    aesm_normalized (GradMemLpOn.memLp_vecEuclideanNorm u.gradMemLp).aestronglyMeasurable
  calc _ ≤ eLpMeanNormOn W t₁ (fun x => u.toFun x - c) := eLpNorm_le_eLpNorm_of_exponent_le ht
    _ ≤ K * euclideanFieldELpMeanNormOn W r₁ u₁.grad := hc
    _ ≤ K * euclideanFieldELpMeanNormOn W r u.grad :=
      mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hr) K

/-- An auxiliary exponent below the dimension reaching `t`. -/
theorem exists_auxiliary_exponent (hd : 2 ≤ d) {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (ht : 0 < t)
    (hrt : r⁻¹ - (d : ℝ)⁻¹ ≤ t⁻¹) :
    ∃ r₁ : ℝ, 1 < r₁ ∧ r₁ ≤ r ∧ r₁ < d ∧ t ≤ sobolevConjugate d r₁ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hrd : r < d
  · refine ⟨r, hr1, le_rfl, hrd, ?_⟩
    have hpos := sobolevConjugate_pos (d := d) (by linarith) hrd
    rw [← inv_le_inv₀ hpos ht, inv_sobolevConjugate (by linarith) hrd]
    exact hrt
  · have hdr : (d : ℝ) = 2 := by linarith [not_lt.mp hrd]
    refine ⟨max (3 / 2) (2 * t / (2 + t)), lt_max_of_lt_left (by norm_num), ?_, ?_, ?_⟩
    · have hr2' : r = 2 := by linarith [not_lt.mp hrd]
      rw [hr2']
      refine max_le (by norm_num) ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    · rw [hdr]
      refine max_lt (by norm_num) ?_
      rw [div_lt_iff₀ (by linarith)]; linarith
    · have hlt : max (3 / 2) (2 * t / (2 + t)) < 2 := by
        refine max_lt (by norm_num) ?_
        rw [div_lt_iff₀ (by linarith)]; linarith
      unfold sobolevConjugate
      rw [hdr, le_div_iff₀ (by linarith)]
      have h2 : 2 * t / (2 + t) ≤ max (3 / 2) (2 * t / (2 + t)) := le_max_right _ _
      rw [div_le_iff₀ (by linarith)] at h2
      nlinarith

theorem exists_centeredSobolev_euclideanBall_of_exponents (hd : 2 ≤ d) {r t : ℝ} (hr1 : 1 < r)
    (hr2 : r ≤ 2) (ht : 0 < t) (hrt : r⁻¹ - (d : ℝ)⁻¹ ≤ t⁻¹) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      CenteredSobolev (euclideanBall z R) (ENNReal.ofReal r) (ENNReal.ofReal t)
        (ENNReal.ofReal R * K) := by
  obtain ⟨r₁, h1, h2, h3, h4⟩ := exists_auxiliary_exponent hd hr1 hr2 ht hrt
  obtain ⟨K, hK, h⟩ := exists_centeredSobolev_euclideanBall hd h1 h3
  refine ⟨K, hK, fun z R hR => (h z hR).of_exponent_le (ENNReal.ofReal_le_ofReal h2)
    (ENNReal.ofReal_le_ofReal h4) (volume_euclideanBall_pos z hR)
    (isOpenBoundedConvexDomain_euclideanBall z hR).volume_lt_top⟩

theorem exists_centeredSobolev_roundAnnulus_of_exponents (hd : 2 ≤ d) {a b r t : ℝ} (ha : 0 < a)
    (hab : a < b) (hr1 : 1 < r) (hr2 : r ≤ 2) (ht : 0 < t) (hrt : r⁻¹ - (d : ℝ)⁻¹ ≤ t⁻¹) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      CenteredSobolev (roundAnnulus z (R * a) (R * b)) (ENNReal.ofReal r) (ENNReal.ofReal t)
        (ENNReal.ofReal R * K) := by
  obtain ⟨r₁, h1, h2, h3, h4⟩ := exists_auxiliary_exponent hd hr1 hr2 ht hrt
  obtain ⟨K, hK, h⟩ := exists_centeredSobolev_roundAnnulus hd ha hab h1 h3
  refine ⟨K, hK, fun z R hR => (h z hR).of_exponent_le (ENNReal.ofReal_le_ofReal h2)
    (ENNReal.ofReal_le_ofReal h4) ?_ ?_⟩
  · exact volume_roundAnnulus_pos (by omega) z (mul_pos hR ha).le
      (mul_lt_mul_of_pos_left hab hR)
  · exact volume_roundAnnulus_lt_top z _ (mul_pos hR (ha.trans hab)).le

end IsotropicDrift.Foundations.NeumannForms
