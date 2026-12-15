/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.NegNorm
import PDEFoundation.Sobolev.W1p.Algebra
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Testing the homogeneous negative norm

Scaling the unit-gradient test class gives the pairing inequality used in
Section 15.
-/

public section

open Filter MeasureTheory PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Strips

variable {d : ℕ} {U : Set (Vec d)}

private theorem supportedApproximation_smul {φ : W1pFunction U 1}
    (hφ : φ.HasSupportedSmoothApproximation) (c : ℝ) :
    (c • φ).HasSupportedSmoothApproximation := by
  obtain ⟨a⟩ := hφ
  refine ⟨{
    approx := fun n => c • a.approx n
    approx_smooth := fun n => (a.approx_smooth n).const_smul c
    approx_hasCompactSupport := fun n => (a.approx_hasCompactSupport n).smul_left
    approx_tsupport_subset := fun n =>
      (tsupport_smul_subset_right (fun _ : Vec d => c) (a.approx n)).trans
        (a.approx_tsupport_subset n)
    tendsto_value := ?_
    tendsto_grad := ?_ }⟩
  · change Tendsto (fun n => eLpNorm (c • a.approx n - c • φ.toFun) 1 (volumeOn U)) _ _
    simpa only [← smul_sub, eLpNorm_const_smul, mul_zero]
      using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) a.tendsto_value (Or.inr enorm_ne_top)
  · intro i
    have heq (n : ℕ) :
        (fun x => (fderiv ℝ (c • a.approx n) x) (basisVec i) - (c • φ).grad x i) =
          c • (fun x => (fderiv ℝ (a.approx n) x) (basisVec i) - φ.grad x i) := by
      ext x
      rw [fderiv_const_smul ((a.approx_smooth n).differentiable (by simp) x),
        smul_apply, W1pFunction.smul_grad]
      exact (mul_sub _ _ _).symm
    simp_rw [heq, eLpNorm_const_smul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (a.tendsto_grad i) (Or.inr enorm_ne_top)

/-- The normalized dual bound applies to every integrable zero-trace test,
with its gradient seminorm as the scaling factor. The actual coefficient
bound in Section 15 supplies `B = R * μ`. -/
theorem abs_average_mul_le_of_negNorm_le {w : Vec d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : negNorm U w ≤ ENNReal.ofReal B)
    (φ : W1pFunction U 1) (hφ : φ.HasSupportedSmoothApproximation)
    (hint : IntegrableOn (fun x => w x * φ x) U) :
    |⨍ x in U, w x * φ x| ≤
      B * (avgLpNorm 1 U (fun x => vecEuclideanNorm (φ.grad x))).toReal := by
  let G := avgLpNorm 1 U (fun x => vecEuclideanNorm (φ.grad x))
  have hfin : G ≠ ⊤ := by
    unfold G avgLpNorm
    by_cases hvol : volume U = 0
    · rw [Measure.restrict_eq_zero.mpr hvol, smul_zero, eLpNorm_measure_zero]
      exact ENNReal.zero_ne_top
    · rw [eLpNorm_smul_measure_of_ne_top (p := 1) ENNReal.one_ne_top, smul_eq_mul]
      refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_) ?_
      · exact ENNReal.inv_ne_top.mpr hvol
      · exact φ.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
      · exact φ.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable
  have hscaled (a : ℝ) (ha : 0 < a) (hGa : G.toReal ≤ a) :
      |⨍ x in U, w x * φ x| ≤ B * a := by
    let ψ := a⁻¹ • φ
    have hψ := supportedApproximation_smul hφ a⁻¹
    have hprod : (fun x => w x * ψ x) = fun x => a⁻¹ * (w x * φ x) := by
      funext x
      change w x * (a⁻¹ * φ x) = _
      ring
    have hψint : IntegrableOn (fun x => w x * ψ x) U := by
      rw [hprod]
      exact hint.const_mul _
    have hψnorm : avgLpNorm 1 U (fun x => vecEuclideanNorm (ψ.grad x)) ≤ 1 := by
      have heq : (fun x => vecEuclideanNorm (ψ.grad x)) =
          a⁻¹ • (fun x => vecEuclideanNorm (φ.grad x)) := by
        funext x
        simp only [ψ, W1pFunction.smul_grad, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha),
          Pi.smul_apply, smul_eq_mul]
      rw [heq, avgLpNorm, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
        abs_of_pos (inv_pos.mpr ha)]
      change ENNReal.ofReal a⁻¹ * G ≤ 1
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      exact ENNReal.ofReal_le_one.mpr ((inv_mul_le_iff₀ ha).mpr (by simpa using hGa))
    have htest : ENNReal.ofReal |⨍ x in U, w x * ψ x| ≤ negNorm U w := by
      unfold negNorm
      exact le_iSup_of_le ψ (le_iSup_of_le hψ (le_iSup_of_le hψnorm (le_iSup_of_le hψint le_rfl)))
    have h := (ENNReal.ofReal_le_ofReal_iff hB).mp (htest.trans hw)
    rw [hprod, average_const_mul, abs_mul, abs_of_pos (inv_pos.mpr ha)] at h
    exact (inv_mul_le_iff₀ ha).mp h |>.trans_eq (mul_comm a B)
  by_cases hG : G.toReal = 0
  · rw [hG, mul_zero]
    by_contra! hpos
    have ha : 0 < |⨍ x in U, w x * φ x| / (B + 1) := div_pos hpos (by linarith)
    have hle := hscaled _ ha (hG ▸ ha.le)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < B + 1)] at hle
    linarith only [hle, hpos]
  · exact hscaled _ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hG)) le_rfl

end IsotropicDrift.Foundations.Strips
