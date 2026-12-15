/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.CgBlock
public import IsotropicDrift.Frozen.Defs.VecPair
public import IsotropicDrift.Construction.OpNorm
public import PDEFoundation.Sobolev.H1.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import IsotropicDrift.Foundations.GaugeSens.Holder
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import IsotropicDrift.Foundations.LABlocks.OpNorm
import Mathlib.MeasureTheory.Integral.Average

/-!
# Hölder estimate for the value term

The paper, Section 12.
-/

public section

open PDE Matrix MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ}

private theorem matVecMul_norm_le_matOpNorm_mul (A : Mat d) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul A ξ) ≤ Construction.matOpNorm A * vecEuclideanNorm ξ := by
  by_cases hξ : vecEuclideanNorm ξ = 0
  · have hz : matVecMul A ξ = 0 := by
      rw [vecEuclideanNorm_eq_zero_iff.mp hξ]
      exact Matrix.mulVec_zero _
    rw [hz, hξ, mul_zero]
    exact le_of_eq (vecEuclideanNorm_eq_zero_iff.mpr rfl)
  have hn : 0 < vecEuclideanNorm ξ :=
    lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (Ne.symm hξ)
  let s : ℝ := (vecEuclideanNorm ξ)⁻¹
  let e := s • ξ
  have he : vecEuclideanNorm e = 1 := by
    rw [show e = s • ξ from rfl, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hξ
  have hb : BddAbove ((fun h : Vec d => vecEuclideanNorm (matVecMul A h)) ''
      {h | vecEuclideanNorm h ≤ 1}) := by
    let K := ∑ i : Fin d, ∑ j : Fin d, |A i j|
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hA (i j : Fin d) : |A i j| ≤ K := by
      exact (Finset.single_le_sum (f := fun k : Fin d => |A i k|)
        (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l : Fin d => ∑ k : Fin d, |A l k|)
          (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg (A l k)) (Finset.mem_univ i))
    have hbound : MatOpNormLE A ((d : ℝ) * K) := by
      simpa only [matOpNormLE_iff, Fintype.card_fin] using opNormLE_of_abs_apply_le hA
    refine ⟨d * K, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (hbound z).trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hK) hz)
  have hle : vecEuclideanNorm (matVecMul A e) ≤ Construction.matOpNorm A :=
    le_csSup hb ⟨e, he.le, rfl⟩
  have hscale : matVecMul A e = s • matVecMul A ξ := Matrix.mulVec_smul ..
  rw [hscale, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le)] at hle
  exact (inv_mul_le_iff₀ hn).mp hle |>.trans_eq (mul_comm _ _)

private theorem matVecMul_transpose_norm_le_matOpNorm_mul (c : Mat d) (v : Vec d) :
    vecEuclideanNorm (matVecMul c.transpose v) ≤ Construction.matOpNorm c * vecEuclideanNorm v := by
  let w := matVecMul c.transpose v
  by_cases h : vecEuclideanNorm w = 0
  · change vecEuclideanNorm w ≤ _
    rw [h]
    exact (vecEuclideanNorm_nonneg _).trans (matVecMul_norm_le_matOpNorm_mul c v)
  have hw := lt_of_le_of_ne (vecEuclideanNorm_nonneg w) (Ne.symm h)
  have hdot : vecNormSq w = vecDot (matVecMul c w) v := by
    change w ⬝ᵥ (cᵀ *ᵥ v) = (c *ᵥ w) ⬝ᵥ v
    rw [dotProduct_mulVec, vecMul_transpose]
  have hsq : vecEuclideanNorm w ^ 2 ≤
      vecEuclideanNorm w * (Construction.matOpNorm c * vecEuclideanNorm v) := calc
    _ = vecDot (matVecMul c w) v := by rw [vecEuclideanNorm_sq, hdot]
    _ ≤ vecEuclideanNorm (matVecMul c w) * vecEuclideanNorm v :=
      (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (matVecMul_norm_le_matOpNorm_mul c w)
      (vecEuclideanNorm_nonneg v)).trans_eq (by ring)
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using hsq) hw

/-- Section 12, the block image of a minimizer has the printed factor
3 on the exterior where the coefficient has operator norm at most 2. -/
theorem cgBlock_mulVec_potentials_norm_le (c : Mat d) (hc : IsUnit (symmPart c).det)
    (hc₂ : Construction.matOpNorm c ≤ 2) (u v : Vec d) :
    let Z := cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v)
    Real.sqrt (Z ⬝ᵥ Z) ≤ 3 * (vecEuclideanNorm u + vecEuclideanNorm v) := by
  dsimp only
  rw [cgBlock_mulVec_potentials c hc]
  let S := vecEuclideanNorm u + vecEuclideanNorm v
  have hS : 0 ≤ S := add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)
  have h₁ : vecEuclideanNorm (c *ᵥ u + cᵀ *ᵥ v) ≤ 2 * S := calc
    _ ≤ vecEuclideanNorm (c *ᵥ u) + vecEuclideanNorm (cᵀ *ᵥ v) := vecEuclideanNorm_add_le _ _
    _ ≤ 2 * vecEuclideanNorm u + 2 * vecEuclideanNorm v := add_le_add
      ((matVecMul_norm_le_matOpNorm_mul c u).trans
        (mul_le_mul_of_nonneg_right hc₂ (vecEuclideanNorm_nonneg _)))
      ((matVecMul_transpose_norm_le_matOpNorm_mul c v).trans
        (mul_le_mul_of_nonneg_right hc₂ (vecEuclideanNorm_nonneg _)))
    _ = _ := (mul_add _ _ _).symm
  have h₂ : vecEuclideanNorm (u - v) ≤ S := by
    rw [sub_eq_add_neg]
    exact (vecEuclideanNorm_add_le _ _).trans_eq (by rw [vecEuclideanNorm_neg])
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) hS, ?_⟩
  change (Sum.elim (c *ᵥ u + cᵀ *ᵥ v) (u - v)) ⬝ᵥ
    (Sum.elim (c *ᵥ u + cᵀ *ᵥ v) (u - v)) ≤ (3 * S) ^ 2
  rw [sumElim_dotProduct_sumElim]
  change vecNormSq (c *ᵥ u + cᵀ *ᵥ v) + vecNormSq (u - v) ≤ (3 * S) ^ 2
  rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq]
  calc
    _ ≤ (2 * S) ^ 2 + S ^ 2 := add_le_add
      (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h₁ _)
      (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h₂ _)
    _ ≤ (3 * S) ^ 2 := by nlinarith only [sq_nonneg S]

/-- Section 12, the normalized value-term estimate on the exterior.
Here E is the exterior outside the unmarked cores, and B is the difference of
the two coefficients. -/
theorem avg_value_integral_le (d : ℕ) (hd : 3 ≤ d)
    {Q E : Set (Vec d)} (hE : MeasurableSet E) (hEQ : E ⊆ Q)
    (u v : H1Function Q) (B : Vec d → Mat d)
    (hu : MemLp (E.indicator fun x => vecEuclideanNorm (u.grad x)) ((4 * d : ℕ) : ℝ≥0∞)
      ((volume Q)⁻¹ • volumeOn Q))
    (hv : MemLp (E.indicator fun x => vecEuclideanNorm (v.grad x)) ((4 * d : ℕ) : ℝ≥0∞)
      ((volume Q)⁻¹ • volumeOn Q))
    (hB : MemLp (E.indicator fun x => Construction.matOpNorm (B x))
      (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) ((volume Q)⁻¹ • volumeOn Q)) :
    ENNReal.ofReal |(∫ x in E, vecDot (v.grad x) (matVecMul (B x) (u.grad x))) / volume.real Q| ≤
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (E.indicator fun x => vecEuclideanNorm (v.grad x)) *
        avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (E.indicator fun x => vecEuclideanNorm (u.grad x)) *
        avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
          (E.indicator fun x => Construction.matOpNorm (B x)) := by
  let a := fun x => vecDot (v.grad x) (matVecMul (B x) (u.grad x))
  have ha := avg_abs_integral_le_mul_avgLpNorm d hd hv hu hB (a := E.indicator a) <|
    Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, a]
        exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_left (matVecMul_norm_le_matOpNorm_mul (B x) (u.grad x))
            (vecEuclideanNorm_nonneg _)).trans_eq (by ring))
      · simp [indicator_of_notMem hx]
  rw [setAverage_eq, smul_eq_mul, integral_indicator hE, Measure.restrict_restrict_of_subset hEQ,
    ← div_eq_inv_mul] at ha
  exact ha

end IsotropicDrift.Foundations.GaugeSens
