/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Homogenization.Ambient.CoefficientField
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Integrability of the quadratic-form magnitudes

Boundedness and coercivity of the coefficient control the primal and dual
weighted magnitudes by the corresponding Euclidean magnitudes.
-/

public section

open PDE Matrix MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

variable {d : ℕ}

/-- A coercive symmetric part is positive definite. -/
theorem symmPart_posDef {a : Mat d} {c : ℝ} (hc : 0 < c)
    (hell : ∀ v, c * vecNormSq v ≤ vecDot v (matVecMul (symmPart a) v)) :
    (symmPart a).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact matTranspose_symmPart a
  · intro v hv
    have hpos : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (fun h => hv (vecNormSq_eq_zero h.symm))
    exact (mul_pos hc hpos).trans_le (hell v)

private theorem sqrt_le_div_sqrt_of_product {q f w c : ℝ} (hq : 0 ≤ q)
    (hf : 0 ≤ f) (hc : 0 < c)
    (hlo : c * w ^ 2 ≤ q) (hhi : q ≤ f * w) :
    Real.sqrt q ≤ (Real.sqrt c)⁻¹ * f := by
  have hcs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  by_cases hqz : q = 0
  · rw [hqz, Real.sqrt_zero]
    exact mul_nonneg (inv_nonneg.mpr hcs.le) hf
  have hqpos := lt_of_le_of_ne hq (Ne.symm hqz)
  have hsq : q ^ 2 ≤ f ^ 2 * w ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hq hhi 2
  have hb : c * q ≤ f ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsq hc.le
    have h2 := mul_le_mul_of_nonneg_left hlo (sq_nonneg f)
    have h3 : (c * q) * q ≤ f ^ 2 * q := by
      calc
        (c * q) * q = c * q ^ 2 := by ring
        _ ≤ c * (f ^ 2 * w ^ 2) := h1
        _ = f ^ 2 * (c * w ^ 2) := by ring
        _ ≤ f ^ 2 * q := h2
    exact le_of_mul_le_mul_right h3 hqpos
  have hroot := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq hf] at hroot
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hcs).2 (by rwa [mul_comm])

/-- The inverse coefficient magnitude is bounded by c⁻¹ᐟ² times the Euclidean norm. -/
theorem fluxMagnitude_le {a : Mat d} {c : ℝ} (hc : 0 < c)
    (hell : ∀ v, c * vecNormSq v ≤ vecDot v (matVecMul (symmPart a) v)) (F : Vec d) :
    fluxMagnitude a F ≤ (Real.sqrt c)⁻¹ * vecEuclideanNorm F := by
  classical
  let s := symmPart a
  let w := s⁻¹ *ᵥ F
  have hdet := (Matrix.isUnit_iff_isUnit_det s).mp (symmPart_posDef hc hell).isUnit
  have hmul : matVecMul s w = F := by
    change s *ᵥ (s⁻¹ *ᵥ F) = F
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv s hdet, Matrix.one_mulVec]
  have hlo : c * vecEuclideanNorm w ^ 2 ≤ vecDot F w := by
    rw [vecEuclideanNorm_sq, vecDot_comm, ← hmul]
    exact hell w
  have hq : 0 ≤ vecDot F w :=
    (mul_nonneg hc.le (sq_nonneg _)).trans hlo
  have hhi : vecDot F w ≤ vecEuclideanNorm F * vecEuclideanNorm w :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul F w)
  exact sqrt_le_div_sqrt_of_product hq (vecEuclideanNorm_nonneg F)
    hc hlo hhi

/-- The symmetric quadratic form uses the same diagonal pairing as the original coefficient. -/
theorem vecDot_matVecMul_symmPart (a : Mat d) (v : Vec d) :
    vecDot v (matVecMul (symmPart a) v) = vecDot v (matVecMul a v) :=
  Homogenization.vecDot_matVecMul_symmPart a v

/-- The primal magnitude is bounded by √B times the Euclidean norm under an operator bound B. -/
theorem formMagnitude_symmPart_le {a : Mat d} {B : ℝ} (hB : 0 ≤ B) (v : Vec d)
    (ha : vecEuclideanNorm (matVecMul a v) ≤ B * vecEuclideanNorm v) :
    formMagnitude (symmPart a) v ≤ Real.sqrt B * vecEuclideanNorm v := by
  rw [formMagnitude, vecDot_matVecMul_symmPart, vecEuclideanNorm, ← Real.sqrt_mul hB]
  apply Real.sqrt_le_sqrt
  calc
    vecDot v (matVecMul a v) ≤ vecEuclideanNorm v * vecEuclideanNorm (matVecMul a v) :=
      (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
    _ ≤ vecEuclideanNorm v * (B * vecEuclideanNorm v) :=
      mul_le_mul_of_nonneg_left ha (vecEuclideanNorm_nonneg _)
    _ = B * vecNormSq v := by rw [← vecEuclideanNorm_sq]; ring

private theorem continuous_formMagnitude :
    Continuous (fun p : Mat d × Vec d => formMagnitude p.1 p.2) := by
  unfold formMagnitude vecDot matVecMul
  fun_prop

private theorem continuous_symmPart : Continuous (symmPart : Mat d → Mat d) := by
  unfold symmPart
  fun_prop

private theorem measurable_matrix_inv : Measurable (Inv.inv : Mat d → Mat d) := by
  have he : (Inv.inv : Mat d → Mat d) =
      fun a => a.det⁻¹ • a.adjugate := by
    funext a
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [he]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Bounded coefficient fields take Euclidean L² gradients to weighted L² magnitudes. -/
theorem memLp_formMagnitude {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → Mat d} {g : X → Vec d} {B : ℝ}
    (hB : 0 ≤ B) (ha : AEMeasurable a μ) (hg : AEStronglyMeasurable g μ)
    (hLp : MemLp (fun x => vecEuclideanNorm (g x)) 2 μ)
    (hbound : ∀ᵐ x ∂μ, vecEuclideanNorm (matVecMul (a x) (g x)) ≤
      B * vecEuclideanNorm (g x)) :
    MemLp (fun x => formMagnitude (symmPart (a x)) (g x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => formMagnitude (symmPart (a x)) (g x)) μ :=
    (continuous_formMagnitude.measurable.comp_aemeasurable
      ((continuous_symmPart.measurable.comp_aemeasurable ha).prodMk hg.aemeasurable)).aestronglyMeasurable
  apply (hLp.const_mul (Real.sqrt B)).mono hm
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ formMagnitude _ _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg _))]
  exact formMagnitude_symmPart_le hB (g x) hx

/-- Coercive coefficient fields take Euclidean Lᵖ fluxes to dual weighted Lᵖ magnitudes. -/
theorem memLp_fluxMagnitude {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → Mat d} {F : X → Vec d} {c : ℝ} {p : ℝ≥0∞}
    (hc : 0 < c) (ha : AEMeasurable a μ) (hF : AEStronglyMeasurable F μ)
    (hLp : MemLp (fun x => vecEuclideanNorm (F x)) p μ)
    (hell : ∀ᵐ x ∂μ, ∀ v, c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) :
    MemLp (fun x => fluxMagnitude (a x) (F x)) p μ := by
  have hInv : AEMeasurable (fun x => (symmPart (a x))⁻¹) μ :=
    measurable_matrix_inv.comp_aemeasurable
      (continuous_symmPart.measurable.comp_aemeasurable ha)
  change MemLp (fun x => formMagnitude (symmPart (a x))⁻¹ (F x)) p μ
  have hm : AEStronglyMeasurable (fun x => formMagnitude (symmPart (a x))⁻¹ (F x)) μ :=
    (continuous_formMagnitude.measurable.comp_aemeasurable
      (hInv.prodMk hF.aemeasurable)).aestronglyMeasurable
  apply (hLp.const_mul (Real.sqrt c)⁻¹).mono hm
  filter_upwards [hell] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ formMagnitude _ _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (vecEuclideanNorm_nonneg _))]
  exact fluxMagnitude_le hc hx (F x)

end IsotropicDrift.Foundations.Truncation
