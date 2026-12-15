/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.MinimizerEnergy
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# The gradient of the zero-trace test

The gradient bounds for the dual minimizer pass to its difference
from the affine load, with a factor (lambda_*^{-1/2}) only on the
full cube (Section 11).
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {Q E : Set (Vec d)}

/-- The integrated floor bound for the first component of the minimizer
on any subregion with its own quantitative floor. -/
theorem setIntegral_floor_mul_gradient_le {c : Vec d → Mat d} {a b : Vec d → Vec d}
    {μ M lam : ℝ} (hc : EllipticOn Q c μ M) (hQ : Bornology.IsBounded Q)
    (ha : MemVectorL2On Q a) (hb : MemVectorL2On Q b)
    (hAvg : (⨍ x in Q, vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))) ≤ 8)
    (hEQ : E ⊆ Q) (hlam : 0 < lam)
    (hf : ∀ᵐ x ∂volume.restrict E, ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq (c x) v) :
    lam * (∫ x in E, vecNormSq (a x)) ≤ 8 * volume.real Q := by
  let q := fun x => vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))
  have hm : ∀ i, MemLp (fun x => vec2 (a x) (b x) i) 2 (volume.restrict Q) := by
    intro i
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  have hq : IntegrableOn q Q := hc.integrable_pairing hm hm
  have h0 : ∀ᵐ x ∂volume.restrict Q, 0 ≤ q x := hc.elliptic.mono fun x hx =>
    (mul_nonneg hc.pos.le (vecNormSq_nonneg _)).trans
      (floor_mul_vecNormSq_le_blockQuad hc.pos hx _ _)
  have hInt : ∫ x in Q, q x ≤ 8 * volume.real Q := by
    by_cases hz : volume Q = 0
    · simp only [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, measureReal_def,
        hz, ENNReal.toReal_zero, mul_zero, le_refl]
    · have hv := ENNReal.toReal_pos hz hQ.measure_lt_top.ne
      change (⨍ x in Q, q x) ≤ 8 at hAvg
      rw [setAverage_eq, smul_eq_mul] at hAvg
      exact ((inv_mul_le_iff₀ hv).mp hAvg).trans_eq (mul_comm _ _)
  rw [← integral_const_mul]
  refine (integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On ha).mono_set hEQ |>.const_mul _)
    (hq.mono_set hEQ) (hf.mono fun x hx => floor_mul_vecNormSq_le_blockQuad hlam hx _ _)).trans ?_
  exact (setIntegral_mono_set hq h0 (Eventually.of_forall hEQ)).trans hInt

/-- Bound the gradient of `h = w - eᵢ · x` on a subregion with floor
`lam/2`, in unnormalized norms (Section 11). -/
theorem test_gradient_bound {c : Vec d → Mat d} {b : Vec d → Vec d} {μ M lam : ℝ}
    (hc : EllipticOn Q c μ M) (hQ : Bornology.IsBounded Q)
    (hEQ : E ⊆ Q) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hf : ∀ᵐ x ∂volume.restrict E, ∀ v : Vec d, (lam / 2) * vecNormSq v ≤ cgSymmNormSq (c x) v)
    (i : Fin d) (h : H10Function Q) (hb : MemVectorL2On Q b)
    (hAvg : let a := fun x => basisVec i + h.grad x
      (⨍ x in Q, vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))) ≤ 8) :
    (vecLpNorm 2 E h.grad).toReal ≤ lam ^ (-(1 / 2 : ℝ)) * (6 * Real.sqrt (volume.real Q)) := by
  let e := basisVec i
  let a := fun x => e + h.grad x
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  have ha : MemVectorL2On Q a := fun i => (memLp_const (e i)).add (h.gradMemL2 i)
  have hh : MemVectorL2On E h.grad := fun i =>
    (h.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hEQ)
  have hbound := setIntegral_floor_mul_gradient_le hc hQ ha hb hAvg hEQ
    (div_pos hlam (by norm_num)) hf
  have ht : IntegrableOn (fun x => vecNormSq (a x)) E :=
    (integrableOn_vecNormSq_of_memVectorL2On ha).mono_set hEQ
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hQ.measure_lt_top.ne (measure_mono hEQ))
  have ht' : IntegrableOn (fun _ : Vec d => (1 : ℝ)) E := integrable_const _
  have hv (x : Vec d) : vecNormSq (h.grad x) ≤ 2 * (vecNormSq (a x) + 1) := by
    have he : h.grad x = a x + -e := by dsimp only [a]; abel
    conv_lhs => rw [he]
    refine (vecNormSq_add_le _ _).trans_eq ?_
    rw [vecNormSq_neg, show vecNormSq e = 1 from vecNormSq_basisVec i]
  have hI : (∫ x in E, vecNormSq (h.grad x)) ≤
      2 * ((∫ x in E, vecNormSq (a x)) + volume.real Q) := by
    calc
      _ ≤ ∫ x in E, 2 * (vecNormSq (a x) + 1) :=
        integral_mono (integrableOn_vecNormSq_of_memVectorL2On hh) ((ht.add ht').const_mul _) hv
      _ = 2 * ((∫ x in E, vecNormSq (a x)) + volume.real E) := by
        rw [integral_const_mul, integral_add ht ht', setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (measureReal_mono hEQ hQ.measure_lt_top.ne) _)
        (by norm_num)
  have hvol : 0 ≤ volume.real Q := measureReal_nonneg
  have hI' : lam * (∫ x in E, vecNormSq (h.grad x)) ≤ 36 * volume.real Q := by
    have h₁ := mul_le_mul_of_nonneg_left hI hlam.le
    have h₂ := mul_le_mul_of_nonneg_right hlam₁ hvol
    linarith only [h₁, h₂, hbound, hvol]
  have hExp : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hlam.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hlam.le _) (by positivity))
  rw [vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq hh.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq]
  rw [mul_pow, mul_pow, hExp, Real.sq_sqrt hvol, inv_mul_eq_div]
  exact (le_div_iff₀ hlam).mpr (by simpa only [show (6 : ℝ) ^ 2 = 36 by norm_num, mul_comm lam] using hI')

end IsotropicDrift.Foundations.ConstitutiveCore
