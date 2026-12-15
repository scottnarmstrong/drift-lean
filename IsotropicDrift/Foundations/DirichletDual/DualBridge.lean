/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.LiftEstimate
public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Ambient.MatrixPerturbation

/-!
# Elementary bridges for the duality step

The paper, Section 15: conversions between the raw norms
used by the constitutive theorem, the grid comparison and the energy bounds.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.Truncation
open IsotropicDrift.Foundations.ConstitutiveCore IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

variable {d : ℕ}

/-- The constitutive norm `‖F‖_{L²(U)}` of a vector field is the square root of the raw energy. -/
theorem vecLpNorm_two_toReal {U : Set (Vec d)} {F : Vec d → Vec d} (hF : MemVectorL2On U F) :
    (vecLpNorm 2 U F).toReal = Real.sqrt (∫ x in U, vecNormSq (F x)) := by
  have hm := hF.memLp_vecEuclideanNorm
  change (eLpNorm (fun x => vecEuclideanNorm (F x)) 2 (volume.restrict U)).toReal = _
  rw [toReal_eLpNorm_two_eq_sqrt_sq hm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (vecEuclideanNorm_sq (F x)))

/-- The floor `λ |v|² ≤ ⟨v, s v⟩` gives `|v| ≤ λ^{-1/2} ⟨v, s v⟩^{1/2}`. -/
theorem vecEuclideanNorm_le_of_floor {s : Mat d} {lam : ℝ} (hlam : 0 < lam) {v : Vec d}
    (h : lam * vecNormSq v ≤ vecDot v (matVecMul s v)) :
    vecEuclideanNorm v ≤ lam ^ (-(1 / 2 : ℝ)) * formMagnitude s v := by
  have hl2 : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hpos : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlam.le _
  have hsq : vecNormSq v ≤ lam⁻¹ * vecDot v (matVecMul s v) := by
    rw [le_inv_mul_iff₀ hlam]
    exact h
  have hnn : 0 ≤ vecDot v (matVecMul s v) :=
    (mul_nonneg hlam.le (vecNormSq_nonneg v)).trans h
  unfold formMagnitude
  apply le_of_sq_le_sq _ (mul_nonneg hpos (Real.sqrt_nonneg _))
  rw [mul_pow, hl2, Real.sq_sqrt hnn, vecEuclideanNorm_sq]
  exact hsq

/-- Closeness `|a - 1| ≤ 1/8` gives `|a v| ≤ 3 ⟨v, a v⟩^{1/2}` (Section 15). -/
theorem vecEuclideanNorm_matVecMul_le_three_mul_sqrt {a : Mat d} (ha : OpNormLe (a - 1) (1 / 8))
    (v : Vec d) :
    vecEuclideanNorm (matVecMul a v) ≤ 3 * Real.sqrt (vecDot v (matVecMul (symmPart a) v)) := by
  have hp : IsMatrixPerturbationLE (1 / 8) a 1 := ha
  have hA := vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hp v
  have hpv := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hp v
  have hq : (7 / 8 : ℝ) * vecEuclideanNorm v ^ 2 ≤ vecDot v (matVecMul (symmPart a) v) := by
    rw [vecEuclideanNorm_sq, vecDot_symmPart_matVecMul]
    convert hpv using 1
    ring
  have hv := vecEuclideanNorm_nonneg v
  have hs : (9 / 10 : ℝ) * vecEuclideanNorm v ≤ Real.sqrt (vecDot v (matVecMul (symmPart a) v)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hq, hv]
  have hA' : vecEuclideanNorm (matVecMul a v) ≤ (9 / 8 : ℝ) * vecEuclideanNorm v := by
    convert hA using 1
    ring
  nlinarith only [hA', hs, hv]

/-- `ballUnion 1.60` lies in the plateaux `fillBalls 3.20`. -/
theorem ballUnion_subset_fillBalls {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) : ballUnion 1.60 H ⊆ fillBalls H 3.20 := by
  intro x hx
  obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hx
  have hr := (hH.1.1 β hβ).1
  have hc : 1 ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
  have hB := mul_le_mul_of_nonneg_right hc hr.le
  change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
  have he : vecEuclideanNorm (x - β.center) < 1.60 * β.radius := hb
  linarith only [he, hr, hB]

/-- The cut fill windows meeting `U` are bounded. -/
theorem isBounded_active_fill {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    {U : Set (Vec d)} (hH : IsAdmissibleHierarchy p.S n H) (hUb : Bornology.IsBounded U)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius)) :
    Bornology.IsBounded (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x) := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Vec d)
  apply (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + 8 * uStar H U)).subset
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  have hxC := mem_connectedComponentIn hx.1
  have h := diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩ y hyx x hxC
  have hdist : dist y x ≤ 8 * uStar H U := by
    rw [dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans h
  exact Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans
    (by linarith only [hdist, Metric.mem_closedBall.mp (hR hx.2)]))

/-- The norm of the grid defect `σ ∇V^♭ - q` is controlled by those of `q` and `∇V^♭`. -/
theorem sqrt_setIntegral_smul_sub_le {T : Set (Vec d)} {q f : Vec d → Vec d}
    (hq : MemVectorL2On T q) (hf : MemVectorL2On T f) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∫ x in T, vecNormSq (a • f x - q x)) ≤
      Real.sqrt (∫ x in T, vecNormSq (q x)) + a * Real.sqrt (∫ x in T, vecNormSq (f x)) := by
  have h := sqrt_setIntegral_vecNormSq_sub_smul_le hq hf ha
  refine le_of_eq_of_le ?_ h
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change vecNormSq (a • f x - q x) = vecNormSq (q x - a • f x)
  rw [← neg_sub, vecNormSq_neg]

end IsotropicDrift.Foundations.DirichletDual
