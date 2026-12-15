/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
public import PDEFoundation.Ambient.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.HarnackCore.Sobolev
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.Coercivity
import PDEFoundation.Measure.LpPower

/-!
# The two energy Sobolev estimates

The compact test in Section 9. This uses the exterior inequality
`e.harnack.sobolev` at Section 9.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools Truncation

variable {d : ℕ}

private theorem critical_exponent_eq (hd : 3 ≤ d) :
    (PDE.sobolevTwoStar d : ℝ≥0∞) = ENNReal.ofReal (HarnackTools.sobolevTwoStar d) := by
  rw [PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd]
  congr 1
  unfold PDE.sobolevConjugate HarnackTools.sobolevTwoStar
  ring

/-- The Sobolev estimates in Section 9 before squaring, with
`volume U` displayed in the coefficient. The exterior estimate is used
on the same compact test as the ordinary zero-boundary inequality. -/
theorem energy_sobolev {d : ℕ} (hd : 3 ≤ d) {U E F : Set (Vec d)}
    (hE : MeasurableSet E) (hFU : F ⊆ U) {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (a : Vec d → Mat d) (hA : AEMeasurable a (volume.restrict U))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (a x) v) ≤ M * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hExtEll : ∀ᵐ x ∂volume.restrict F, ∀ v : Vec d,
      1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (w : H10Function U) {CS : ℝ} (hCS : 0 ≤ CS)
    (hSobolev : eLpNorm w.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E)) ≤
      ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 w.grad) :
    let X := ∫ x in U, vecDot (w.grad x) (matVecMul (symmPart (a x)) (w.grad x))
    let C := max (CS / Real.sqrt (1 / 2)) (zeroBoundarySobolevConstantTwo d : ℝ)
    eLpNorm w.toFun (ENNReal.ofReal (2 * harnackKappa d)) (weightedMeasure U E lam) ≤
      ((2 : ℝ≥0∞) ^ (2 * harnackKappa d)⁻¹ * (volume U) ^ (1 / (4 * (d : ℝ)))) *
        ENNReal.ofReal (C * Real.sqrt X) ∧
    eLpNorm w.toFun (PDE.sobolevTwoStar d) (volume.restrict U) ≤
      ENNReal.ofReal ((zeroBoundarySobolevConstantTwo d : ℝ) * Real.sqrt X / Real.sqrt lam) := by
  intro X C
  let g := w.grad
  let W := fun x => formMagnitude (symmPart (a x)) (g x)
  have hg := w.gradMemL2.memLp_vecEuclideanNorm
  have hgm : AEStronglyMeasurable g (volume.restrict U) :=
    (memLp_pi_iff.mpr w.gradMemL2).aestronglyMeasurable
  have hW : MemLp W 2 (volume.restrict U) :=
    memLp_formMagnitude hM hA hgm hg (hbound.mono fun _ hx => hx _)
  have hX : (eLpNorm W 2 (volume.restrict U)).toReal ^ 2 = X := by
    rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hW]
    apply integral_congr_ae
    filter_upwards [hEll] with x hx
    exact Real.sq_sqrt ((mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx (g x)))
  have hXroot : Real.sqrt X = (eLpNorm W 2 (volume.restrict U)).toReal := by
    rw [← hX, Real.sqrt_sq ENNReal.toReal_nonneg]
  have grad_le {S : Set (Vec d)} (hSU : S ⊆ U) {c : ℝ} (hc : 0 < c)
      (hell : ∀ᵐ x ∂volume.restrict S, ∀ v : Vec d,
        c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) :
      euclideanFieldELpNormOn S 2 g ≤ ENNReal.ofReal (Real.sqrt X / Real.sqrt c) := by
    have hsub := Measure.restrict_mono_set volume hSU
    have hgS := hg.mono_measure hsub
    have h := toReal_grad_norm_le_of_coercive hsub hc hgS hW hell
    rw [← hXroot, inv_mul_eq_div] at h
    exact (ENNReal.ofReal_toReal hgS.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  have hext := grad_le hFU (show (0 : ℝ) < 1 / 2 by norm_num) hExtEll
  have he : eLpNorm w.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E)) ≤
      ENNReal.ofReal ((CS / Real.sqrt (1 / 2)) * Real.sqrt X) := by
    refine hSobolev.trans ?_
    calc
      _ ≤ ENNReal.ofReal CS * ENNReal.ofReal (Real.sqrt X / Real.sqrt (1 / 2)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hCS]; congr 1; ring
  have hs := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w
  have ho : eLpNorm w.toFun (PDE.sobolevTwoStar d) (volume.restrict U) ≤
      ENNReal.ofReal ((zeroBoundarySobolevConstantTwo d : ℝ) * Real.sqrt X / Real.sqrt lam) := by
    refine hs.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, mul_div_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    gcongr
    exact grad_le Subset.rfl hlam hEll
  refine ⟨?_, ho⟩
  rw [critical_exponent_eq hd] at he ho
  convert weighted_sobolev_norm_le hd hE hlam hlam₁ w.memL2.aestronglyMeasurable he ho using 2
  rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]

end IsotropicDrift.Foundations.HarnackCore

end
