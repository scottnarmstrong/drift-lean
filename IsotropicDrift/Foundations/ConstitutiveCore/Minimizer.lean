/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ExcessAtMost
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
public import PDEFoundation.Ambient.Basis

/-!
# The constitutive comparison's test pair

The paper, Section 11.
-/

public section

open Matrix MeasureTheory

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem quadratic_le_of_excess {A : Mat2 d} {σ e : ℝ}
    (hA : A.IsSymm) (hσ : 0 < σ) (he : 0 ≤ e) (h : matrixExcess A σ ≤ e)
    (i : Fin d) :
    let p := PDE.basisVec i
    Sum.elim p (σ • p) ⬝ᵥ (A *ᵥ Sum.elim p (σ • p)) ≤ 2 * σ * (1 + e) := by
  intro p
  have hpsd := (matrixExcess_le_iff hA hσ he).mp h
  have hq := hpsd.dotProduct_mulVec_nonneg (Sum.elim p (σ • p))
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_bSigma_mulVec] at hq
  have hpp : p ⬝ᵥ p = 1 := PDE.vecNormSq_basisVec i
  simp only [smul_dotProduct, smul_eq_mul, hpp, mul_one] at hq
  rw [← mul_assoc σ⁻¹ σ, inv_mul_cancel₀ hσ.ne', one_mul] at hq
  linarith only [hq]

/-- The minimizer at load `(eᵢ, σ eᵢ)` has the energy and residual bounds in
`e.const.min` (Section 11). Here the coefficient is the
one used in the minimization, namely `Bᵗ` at the application in the paper. The residual
square is written with `Θ = s⁻¹ (J - k ∇w)`, so `|∇w - Θ|²_s = |c ∇w - J|²_{s⁻¹}`. -/
theorem exists_constitutive_minimizer {Q : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    {σ e : ℝ} (hQ : Q.Nonempty) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2)
    (he : 0 ≤ e) (he' : e ≤ 1) (hexcess : ExcessAtMost Q c σ e) (i : Fin d) :
    let p := PDE.basisVec i
    ∃ (h : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g ∧
      let a := fun x => p + h.grad x
      let b := fun x => σ • p + g x
      let S := ⨍ x in Q, vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))
      S ≤ 2 * σ * (1 + e) ∧ S ≤ 8 ∧
      (⨍ x in Q, cgSymmNormSq (c x) (a x - cgTheta (c x) (a x) (b x))) ≤ 4 * e := by
  intro p
  obtain ⟨hdata, A, hA, hE⟩ := hexcess
  obtain ⟨ho, hb, μ, M, hc⟩ := isCGData_iff_exists_ellipticOn.mp hdata
  have hV : 0 < volume.real Q := ENNReal.toReal_pos (ho.measure_pos volume hQ).ne' hb.measure_lt_top.ne
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have hbound := quadratic_le_of_excess hA.1 hσpos he hE i
  have hA' := (isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA
  obtain ⟨h, g, hg, hval⟩ := (hA'.2 p (σ • p)).1
  let a := fun x => p + h.grad x
  let b := fun x => σ • p + g x
  let E := fun x => Sum.elim (a x) (b x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (a x) (b x))
  change (1 / 2 : ℝ) * (Sum.elim p (σ • p) ⬝ᵥ (A *ᵥ Sum.elim p (σ • p))) =
    ⨍ x in Q, (1 / 2 : ℝ) * E x at hval
  have henergy : (⨍ x in Q, E x) = Sum.elim p (σ • p) ⬝ᵥ (A *ᵥ Sum.elim p (σ • p)) := by
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul] at hval ⊢
    linarith only [hval]
  have hu : 2 * σ * (1 + e) ≤ 8 := by
    calc
      _ ≤ 2 * 2 * (1 + e) := by
        gcongr
      _ ≤ _ := by linarith only [he']
  have hres := setIntegral_admissible_energy ho hb hc p (σ • p) h hg
  have hpp : p ⬝ᵥ (σ • p) = σ := by
    rw [dotProduct_smul, smul_eq_mul, show p ⬝ᵥ p = 1 from PDE.vecNormSq_basisVec i, mul_one]
  change (∫ x in Q, E x) =
    2 * (volume.real Q * (p ⬝ᵥ (σ • p))) +
      ∫ x in Q, cgSymmNormSq (c x) (a x - cgTheta (c x) (a x) (b x)) at hres
  rw [hpp] at hres
  have hnorm (t : ℝ) : (volume.real Q)⁻¹ * (volume.real Q * t) = t := by
    rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hr : (⨍ x in Q, cgSymmNormSq (c x) (a x - cgTheta (c x) (a x) (b x))) =
      (⨍ x in Q, E x) - 2 * σ := by
    simp only [setAverage_eq, smul_eq_mul]
    rw [hres, mul_add, ← mul_left_comm 2, hnorm]
    ring
  refine ⟨h, g, (isSolZero_iff_isSolenoidalZero g).mpr hg, ?_, ?_, ?_⟩
  · change (⨍ x in Q, E x) ≤ _
    exact henergy.le.trans hbound
  · exact (henergy.le.trans hbound).trans hu
  · rw [hr]
    calc
      _ ≤ 2 * σ * (1 + e) - 2 * σ := sub_le_sub_right (henergy.le.trans hbound) _
      _ = (2 * σ) * e := by ring
      _ ≤ 4 * e := mul_le_mul_of_nonneg_right (by linarith only [hσ']) he

end IsotropicDrift.Foundations.ConstitutiveCore
