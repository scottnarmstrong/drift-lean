/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy of a cutoff times the power

The product rule in Section 9 of an earlier version.
-/

public section

open PDE Matrix MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

private theorem formMagnitude_sq_add_le {d : ℕ} {s : Mat d} (hs : s.PosDef) (v w : Vec d) :
    formMagnitude s (v + w) ^ 2 ≤ 2 * (formMagnitude s v ^ 2 + formMagnitude s w ^ 2) := by
  have hn (z : Vec d) : 0 ≤ vecDot z (matVecMul s z) := hs.posSemidef.dotProduct_mulVec_nonneg z
  simp only [formMagnitude, Real.sq_sqrt (hn _)]
  have hneg := hn (v - w)
  change (v + w) ⬝ᵥ (s *ᵥ (v + w)) ≤ 2 * (v ⬝ᵥ (s *ᵥ v) + w ⬝ᵥ (s *ᵥ w))
  change 0 ≤ (v - w) ⬝ᵥ (s *ᵥ (v - w)) at hneg
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, dotProduct_add,
    sub_dotProduct, dotProduct_sub] at hneg ⊢
  linarith only [hneg]

private theorem formMagnitude_smul {d : ℕ} (s : Mat d) (v : Vec d) (c : ℝ) :
    formMagnitude s (c • v) = |c| * formMagnitude s v := by
  change Real.sqrt ((c • v) ⬝ᵥ (s *ᵥ (c • v))) = |c| * Real.sqrt (v ⬝ᵥ (s *ᵥ v))
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- In Section 9 of an earlier version, the energy of `ξ Z` is at most twice the energy of
`ξ ∇Z` plus four times the squared cutoff error. -/
theorem cutoff_product_energy_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {A : X → Mat d} {v w : X → Vec d} {ξ Z : X → ℝ}
    (hS : ∀ᵐ x ∂μ, (symmPart (A x)).PosDef)
    (hA : ∀ᵐ x ∂μ, w x ≠ 0 →
      vecEuclideanNorm (matVecMul (A x) (w x)) ≤ 2 * vecEuclideanNorm (w x)) :
    let I := fun x => |ξ x| * formMagnitude (symmPart (A x)) (v x)
    let P := fun x => |Z x| * vecEuclideanNorm (w x)
    let g := fun x => ξ x • v x + Z x • w x
    let F := fun x => formMagnitude (symmPart (A x)) (g x)
    MemLp I 2 μ → MemLp P 2 μ → MemLp F 2 μ →
    (∫ x, vecDot (g x) (matVecMul (symmPart (A x)) (g x)) ∂μ) ≤
      2 * (eLpNorm I 2 μ).toReal ^ 2 + 4 * (eLpNorm P 2 μ).toReal ^ 2 := by
  intro I P g F hI hP hF
  have hsq : (fun x => vecDot (g x) (matVecMul (symmPart (A x)) (g x))) =ᵐ[μ]
      fun x => F x ^ 2 := by
    filter_upwards [hS] with x hx
    exact (Real.sq_sqrt (hx.posSemidef.dotProduct_mulVec_nonneg (g x))).symm
  have hb : (fun x => F x ^ 2) ≤ᵐ[μ] fun x => 2 * I x ^ 2 + 4 * P x ^ 2 := by
    filter_upwards [hS, hA] with x hs ha
    have hcut : vecEuclideanNorm (matVecMul (A x) (w x)) ≤ 2 * vecEuclideanNorm (w x) := by
      by_cases hw : w x = 0
      · rw [hw, show matVecMul (A x) (0 : Vec d) = 0 from Matrix.mulVec_zero _]
        simp only [vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero, le_rfl]
      · exact ha hw
    have hq := formMagnitude_symmPart_le (by norm_num : (0 : ℝ) ≤ 2) (w x) hcut
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have haux : |Z x| ^ 2 * formMagnitude (symmPart (A x)) (w x) ^ 2 ≤
        |Z x| ^ 2 * (2 * vecEuclideanNorm (w x) ^ 2) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg |Z x|)
    calc
      F x ^ 2 ≤ 2 * (I x ^ 2 + (|Z x| * formMagnitude (symmPart (A x)) (w x)) ^ 2) := by
        dsimp only [F, g, I]
        simpa only [formMagnitude_smul] using formMagnitude_sq_add_le hs (ξ x • v x) (Z x • w x)
      _ = 2 * I x ^ 2 + 2 * (|Z x| ^ 2 * formMagnitude (symmPart (A x)) (w x) ^ 2) := by
        rw [mul_pow]
        ring
      _ ≤ 2 * I x ^ 2 + 2 * (|Z x| ^ 2 * (2 * vecEuclideanNorm (w x) ^ 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left haux (by norm_num))
      _ = 2 * I x ^ 2 + 4 * P x ^ 2 := by
        change _ = 2 * I x ^ 2 + 4 * (|Z x| * vecEuclideanNorm (w x)) ^ 2
        rw [mul_pow]
        ring
  rw [integral_congr_ae hsq, PDE.toReal_eLpNorm_two_sq_eq_integral_sq hI,
    PDE.toReal_eLpNorm_two_sq_eq_integral_sq hP, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hI.integrable_sq.const_mul _) (hP.integrable_sq.const_mul _)]
  exact integral_mono_ae hF.integrable_sq ((hI.integrable_sq.const_mul _).add
    (hP.integrable_sq.const_mul _)) hb

end IsotropicDrift.Foundations.HarnackCore

end
