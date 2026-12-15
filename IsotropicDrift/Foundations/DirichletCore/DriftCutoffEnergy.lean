/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.FormEnergy
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.Ch4.H10
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Weighted energy and the cross term under the exceptional cutoff

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Foundations.Truncation

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem formMagnitude_le_two_of_symm_bound {s : Mat d} {v : Vec d}
    (h : vecEuclideanNorm (matVecMul s v) ≤ 2 * vecEuclideanNorm v) :
    formMagnitude s v ≤ 2 * vecEuclideanNorm v := by
  apply (Real.sqrt_le_left (mul_nonneg two_pos.le (vecEuclideanNorm_nonneg _))).mpr
  have hh := (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul v (matVecMul s v))
  exact hh.trans ((mul_le_mul_of_nonneg_left h (vecEuclideanNorm_nonneg v)).trans (by
    have := sq_nonneg (vecEuclideanNorm v)
    nlinarith only [this]))

/-- The two cutoff-gradient terms in the drift test are bounded by A + 2Y
and 3AY respectively, in the unnormalized energy convention of Section 15. -/
theorem drift_cutoff_energy_bounds (hU : IsOpen U)
    {c : Vec d → Mat d} {κ B : ℝ} (hc : RoughDrift.IsBoundedCoercive c U κ B) (hκ : 0 < κ)
    (z : H10Function U) {ψ : Vec d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hψ : EucLip L ψ)
    (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hOff : ∀ᵐ x ∂volume.restrict U, classicalGradient ψ x ≠ 0 →
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (c x) v) ≤ 3 * formMagnitude (symmPart (c x)) v) ∧
        ∀ v : Vec d, vecEuclideanNorm (matVecMul (symmPart (c x)) v) ≤ 2 * vecEuclideanNorm v) :
    let w := mulLipOfH10 hU z hψ hL (M := 1)
      (fun x => (abs_of_nonneg (hRange x).1).trans_le (hRange x).2)
    let A := fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)
    let Y := fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x)
    MemLp A 2 (volume.restrict U) ∧ MemLp Y 2 (volume.restrict U) ∧
    (eLpNorm (fun x => formMagnitude (symmPart (c x)) (w.grad x)) 2 (volume.restrict U)).toReal ≤
      (eLpNorm A 2 (volume.restrict U)).toReal + 2 * (eLpNorm Y 2 (volume.restrict U)).toReal ∧
    |∫ x in U, (ψ x * z.toFun x) *
        vecDot (matVecMul (c x) (z.grad x)) (classicalGradient ψ x)| ≤
      3 * (eLpNorm A 2 (volume.restrict U)).toReal * (eLpNorm Y 2 (volume.restrict U)).toReal := by
  intro w A Y
  let G := fun x => ψ x • z.grad x
  let Z := fun x => z.toFun x • classicalGradient ψ x
  have hψL : MemLp ψ ⊤ (volume.restrict U) :=
    memLp_top_of_bound (hψ.continuous hL).aestronglyMeasurable 1 (.of_forall fun x =>
      (Real.norm_of_nonneg (hRange x).1).trans_le (hRange x).2)
  have hG : MemVectorL2On U G := fun j => hψL.fun_mul (z.gradMemL2 j)
  have hZ : MemVectorL2On U Z := by
    intro j
    refine ((w.gradMemL2 j).sub (hG j)).ae_eq ?_
    exact Filter.Eventually.of_forall fun x => by
      change G x j + Z x j - G x j = Z x j
      ring
  have hYA : (fun x => vecEuclideanNorm (Z x)) = Y := by
    funext x
    exact vecEuclideanNorm_smul (z.toFun x) (classicalGradient ψ x)
  have hY : MemLp Y 2 (volume.restrict U) := hYA ▸ hZ.memLp_vecEuclideanNorm
  have hCA : (fun x => formMagnitude (symmPart (c x)) (G x)) = A := by
    funext x
    dsimp only [G, A]
    rw [formMagnitude_smul, abs_of_nonneg (hRange x).1]
  have hA := hCA ▸ (memLp_formMagnitude_energy hc hκ.le hG).1
  let D := fun x => formMagnitude (symmPart (c x)) (Z x)
  have hD : MemLp D 2 (volume.restrict U) := (memLp_formMagnitude_energy hc hκ.le hZ).1
  have hD₂ : eLpNorm D 2 (volume.restrict U) ≤ 2 * eLpNorm Y 2 (volume.restrict U) := by
    have hPoint : ∀ᵐ x ∂volume.restrict U, ‖D x‖ ≤ 2 * ‖Y x‖ := by
      filter_upwards [hOff] with x hx
      have hD₀ : 0 ≤ D x := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hD₀, ← hYA]
      change D x ≤ 2 * ‖vecEuclideanNorm (Z x)‖
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      by_cases hz : classicalGradient ψ x = 0
      · change formMagnitude (symmPart (c x)) (Z x) ≤ 2 * vecEuclideanNorm (Z x)
        have hZ₀ : Z x = 0 := by dsimp only [Z]; rw [hz, smul_zero]
        rw [hZ₀]
        simp [formMagnitude, vecDot, vecEuclideanNorm, vecNormSq]
      · exact formMagnitude_le_two_of_symm_bound ((hx hz).2 (Z x))
    simpa only [ENNReal.ofReal_ofNat] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      hD.aestronglyMeasurable hPoint 2
  have hT := formMagnitude_eLpNorm_add_le hc hκ hG hZ
  change eLpNorm (fun x => formMagnitude (symmPart (c x)) (w.grad x)) 2 (volume.restrict U) ≤
    _ + eLpNorm D 2 (volume.restrict U) at hT
  rw [hCA] at hT
  have hTN := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hA.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hY.eLpNorm_ne_top⟩)
    (hT.trans (add_le_add le_rfl hD₂))
  rw [ENNReal.toReal_add hA.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hY.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hTN
  refine ⟨hA, hY, hTN, ?_⟩
  let f := fun x => (ψ x * z.toFun x) * vecDot (matVecMul (c x) (z.grad x)) (classicalGradient ψ x)
  have he : f = fun x => vecDot (matVecMul (c x) (G x)) (Z x) := by
    funext x
    unfold f G Z
    change _ = (c x).mulVec (ψ x • z.grad x) ⬝ᵥ (z.toFun x • classicalGradient ψ x)
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change (ψ x * z.toFun x) * ((c x).mulVec (z.grad x) ⬝ᵥ classicalGradient ψ x) =
      ψ x * (z.toFun x * ((c x).mulVec (z.grad x) ⬝ᵥ classicalGradient ψ x))
    ring
  have hI : IntegrableOn f U := he ▸ integrableOn_vecDot_of_memVectorL2On
    (hc.memVectorL2On_matVecMul hG) hZ
  have hAA : ∀ x, 0 ≤ A x := fun x => mul_nonneg (hRange x).1 (Real.sqrt_nonneg _)
  have hYY : ∀ x, 0 ≤ Y x := fun x => mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)
  have hP : ∀ᵐ x ∂volume.restrict U, |f x| ≤ 3 * (A x * Y x) := by
    filter_upwards [hOff] with x hx
    by_cases hz : classicalGradient ψ x = 0
    · change |(ψ x * z.toFun x) * vecDot (matVecMul (c x) (z.grad x)) (classicalGradient ψ x)| ≤ _
      rw [hz]
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (hAA x) (hYY x))
    · dsimp only [f, A, Y]
      rw [abs_mul, abs_mul, abs_of_nonneg (hRange x).1]
      calc
        _ ≤ (ψ x * |z.toFun x|) *
            (vecEuclideanNorm (matVecMul (c x) (z.grad x)) * vecEuclideanNorm (classicalGradient ψ x)) :=
          mul_le_mul_of_nonneg_left (abs_vecDot_le_vecEuclideanNorm_mul _ _) (mul_nonneg (hRange x).1 (abs_nonneg _))
        _ ≤ (ψ x * |z.toFun x|) *
            ((3 * formMagnitude (symmPart (c x)) (z.grad x)) * vecEuclideanNorm (classicalGradient ψ x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hx hz).1 _) (vecEuclideanNorm_nonneg _))
            (mul_nonneg (hRange x).1 (abs_nonneg _))
        _ = _ := by ring
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in U, |f x| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ x in U, 3 * (A x * Y x) := integral_mono_ae hI.abs ((hA.integrable_mul hY).const_mul _) hP
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RoughDrift.abs_integral_mul_le hA hY))
        (by norm_num)

end IsotropicDrift.Foundations.DirichletCore
