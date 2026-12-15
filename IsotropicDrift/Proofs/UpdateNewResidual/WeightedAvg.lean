/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# A weighted sum of normalized norms (Section 11)

If `|f| ≤ Σ_{z ∈ T} w_z |Q_z|` a.e. on `U` with `0 ≤ w_z ≤ W` and each `‖Q_z‖_{L̲^e(U)} ≤ b`, then
`‖f‖_{L̲^e(U)} ≤ |T| W b`. This is the summation over the partition used for `𝐉_ν - 𝒥𝐪_{z₀}` and
`∇·𝐉_ν`, with only the balls `B_S(x)` involved.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {ι : Type*}

/-- **The weighted sum of normalized norms.** -/
theorem newres_weighted_avg_le {e : ℝ≥0∞} (he : 1 ≤ e) {U : Set (Vec d)} {b W : ℝ}
    (hW : 0 ≤ W) (T : Finset ι) (w : ι → Vec d → ℝ) (Q : ι → Vec d → Vec d)
    (f : Vec d → ℝ)
    (hw : ∀ᵐ y ∂volume.restrict U, ∀ z ∈ T, 0 ≤ w z y ∧ w z y ≤ W)
    (hQ : ∀ z ∈ T, vecAvgLpNorm e U (Q z) ≤ ENNReal.ofReal b)
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (hdom : ∀ᵐ y ∂volume.restrict U, |f y| ≤ ∑ z ∈ T, w z y * vecEuclideanNorm (Q z y)) :
    avgLpNorm e U f ≤ ENNReal.ofReal ((T.card : ℝ) * W * b) := by
  classical
  let μ : Measure (Vec d) := (volume U)⁻¹ • volume.restrict U
  have hμ : volume.restrict U ≪ volume.restrict U := Measure.AbsolutelyContinuous.refl _
  have hac : ∀ P : Vec d → Prop, (∀ᵐ y ∂volume.restrict U, P y) → ∀ᵐ y ∂μ, P y := fun P h =>
    h.filter_mono (Measure.ae_mono' (Measure.smul_absolutelyContinuous (c := (volume U)⁻¹)
      (μ := volume.restrict U)))
  let F (z : ι) : Vec d → ℝ := fun y => W * vecEuclideanNorm (Q z y)
  have hfm : AEStronglyMeasurable f μ := hf.mono_ac
    (Measure.smul_absolutelyContinuous (c := (volume U)⁻¹) (μ := volume.restrict U))
  have hdom' : ∀ᵐ y ∂μ, ‖f y‖ ≤ (∑ z ∈ T, F z) y := by
    filter_upwards [hac _ hw, hac _ hdom] with y hy1 hy2
    rw [Real.norm_eq_abs, Finset.sum_apply]
    refine hy2.trans (Finset.sum_le_sum fun z hz => ?_)
    exact mul_le_mul_of_nonneg_right (hy1 z hz).2 (vecEuclideanNorm_nonneg _)
  have hF : ∀ z ∈ T, eLpNorm (F z) e μ ≤ ENNReal.ofReal W * ENNReal.ofReal b := by
    intro z hz
    have hFz : F z = W • (fun y => vecEuclideanNorm (Q z y)) := by
      funext y; simp [F]
    rw [hFz, eLpNorm_const_smul, Real.enorm_eq_ofReal hW]
    exact mul_le_mul_right (hQ z hz) _
  calc avgLpNorm e U f = eLpNorm f e μ := rfl
    _ ≤ eLpNorm (∑ z ∈ T, F z) e μ := eLpNorm_mono_ae_real hfm hdom'
    _ ≤ ∑ z ∈ T, eLpNorm (F z) e μ := eLpNorm_sum_le he
    _ ≤ ∑ _z ∈ T, ENNReal.ofReal W * ENNReal.ofReal b := Finset.sum_le_sum hF
    _ = ENNReal.ofReal ((T.card : ℝ) * W * b) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

end IsotropicDrift.Construction

end
