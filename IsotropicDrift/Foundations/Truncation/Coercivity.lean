/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import PDEFoundation.Measure.LpPower

/-!
# Coercivity in the truncation estimate

On the Sobolev control set, the weighted energy dominates the Euclidean
gradient seminorm. On the entire domain, vanishing weighted energy forces
a zero-trace test to vanish.
-/

public section

open PDE MeasureTheory
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

variable {d : ℕ} {U : Set (Vec d)} {a : Vec d → Mat d}

/-- The ellipticity constant on a restricted measure controls the gradient
seminorm there through the full weighted energy. -/
theorem toReal_grad_norm_le_of_coercive {μ ν : Measure (Vec d)} (hν : ν ≤ μ)
    {lam : ℝ} (hlam : 0 < lam) {g : Vec d → Vec d}
    (hg : MemLp (fun x => vecEuclideanNorm (g x)) 2 ν)
    (hW : MemLp (fun x => formMagnitude (symmPart (a x)) (g x)) 2 μ)
    (hell : ∀ᵐ x ∂ν, ∀ v, lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) :
    (eLpNorm (fun x => vecEuclideanNorm (g x)) 2 ν).toReal ≤
      (Real.sqrt lam)⁻¹ * (eLpNorm (fun x => formMagnitude (symmPart (a x)) (g x)) 2 μ).toReal := by
  let G := fun x => vecEuclideanNorm (g x)
  let W := fun x => formMagnitude (symmPart (a x)) (g x)
  have hpoint : ∀ᵐ x ∂ν, ‖Real.sqrt lam * G x‖ ≤ ‖W x‖ := by
    filter_upwards [hell] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg _)),
      Real.norm_of_nonneg (show 0 ≤ W x from Real.sqrt_nonneg _)]
    exact sqrt_mul_vecEuclideanNorm_le_formMagnitude hlam.le (g x) (hx _)
  have hnorm : eLpNorm (fun x => Real.sqrt lam * G x) 2 ν ≤ eLpNorm W 2 μ :=
    (eLpNorm_mono_ae (hg.const_mul _).aestronglyMeasurable hpoint).trans
      (eLpNorm_mono_measure W hν)
  change eLpNorm (Real.sqrt lam • G) 2 ν ≤ _ at hnorm
  rw [eLpNorm_const_smul] at hnorm
  have hreal := ENNReal.toReal_mono hW.eLpNorm_ne_top hnorm
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hreal
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hlam)).2 (by rwa [mul_comm])

/-- A zero-trace function with zero weighted seminorm vanishes almost everywhere
when the symmetric part is coercive on the domain. -/
theorem ae_eq_zero_of_weighted_norm_zero (hd : 3 ≤ d) (w : H10Function U)
    {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ v,
      c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hW : MemLp (fun x => formMagnitude (symmPart (a x)) (w.toH1Function.grad x))
      2 (volume.restrict U))
    (hzero : (eLpNorm (fun x => formMagnitude (symmPart (a x)) (w.toH1Function.grad x))
      2 (volume.restrict U)).toReal = 0) :
    w.toH1Function.toFun =ᵐ[volume.restrict U] 0 := by
  have hg := w.toH1Function.gradMemL2.memLp_vecEuclideanNorm
  have hle := toReal_grad_norm_le_of_coercive le_rfl hc hg hW hell
  rw [hzero, mul_zero] at hle
  have hz := le_antisymm hle ENNReal.toReal_nonneg
  have hgrad : euclideanFieldELpNormOn U 2 w.toH1Function.grad = 0 :=
    (ENNReal.toReal_eq_toReal_iff'
      hg.eLpNorm_ne_top ENNReal.zero_ne_top).mp (hz.trans ENNReal.toReal_zero.symm)
  have hSob := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w
  rw [hgrad, mul_zero] at hSob
  have hst : (sobolevTwoStar d : ℝ≥0∞) ≠ 0 := by
    have hpos : 0 < (d : ℝ≥0) - 2 := tsub_pos_of_lt (by exact_mod_cast (show 2 < d by omega))
    rw [ENNReal.coe_ne_zero, sobolevTwoStar]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hpos.ne'
  exact (eLpNorm_eq_zero_iff hst).mp (le_antisymm hSob bot_le)

end IsotropicDrift.Foundations.Truncation
