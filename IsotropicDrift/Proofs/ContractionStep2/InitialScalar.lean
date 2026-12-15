/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Contraction.CoefficientBounds
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.StageZero.CoarseBounds

/-! # The initial reference scalar in the accumulated increment bound (Section 10) -/

public section

open PDE Matrix Set MeasureTheory
open scoped MatrixOrder

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem diagonal_bound_of_block_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Set (Vec d)}
    {A : Ω → Mat2 d} {a : Ω → CoeffField d} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q)
    (hne : Q.Nonempty)
    (hA : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn Q (a ω) μ M) ∧ IsCoarseGrained Q (a ω) (A ω))
    (hInt : ∀ i j, Integrable (fun ω => A ω i j) P) (j : Fin d ⊕ Fin d) {b : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict Q, blockMatrix (a ω x) j j ≤ b) :
    expectedMatrix A P j j ≤ b := by
  classical
  have hbound : ∀ᵐ ω ∂P, A ω j j ≤ b := by
    filter_upwards [hA, hb] with ω hAw hbw
    obtain ⟨⟨_, _, he⟩, hAw⟩ := hAw
    have h := StageZero.coarse_quadratic_le_of_ae_le hQ hQb hne he hAw (Pi.single j 1)
      (hbw.mono fun x hx => by simpa using hx)
    simpa using h
  change (∫ ω, A ω j j ∂P) ≤ b
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (hInt j j) (integrable_const b) hbound

/-- The diagonal bounds for the original coefficient give
`1 ≤ σ₀ ≤ 1 + c₀`, for the reference scalar in the run relation. -/
theorem initial_reference_scalar_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : DimensionalConstants d)
    {a : Ω → Vec d → Mat d} {Lam σ : ℝ} (hd : 0 < d) (hLam : 1 ≤ Lam)
    (hL : Lam ≤ 1 + K.c0) (ha : Measurable (Function.uncurry a))
    (hEll : Ellipticity P 1 Lam a) (m : ℕ)
    (href : IsMeanReferenceScalar P (triadicCube d m) a σ) :
    1 ≤ σ ∧ σ ≤ 1 + K.c0 := by
  classical
  let R := (3 : ℝ) ^ m
  let Q := cube (0 : Vec d) R
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube (0 : Vec d) R
  have hR : 0 < R := by dsimp [R]; positivity
  have hne : Q.Nonempty := by
    dsimp only [Q]
    rw [PoincareForms.cube_eq_metric_ball _ hR]
    exact ⟨0, Metric.mem_ball_self (half_pos hR)⟩
  obtain ⟨X, ⟨A, hA, hInt, rfl⟩, a₁, a₂, ha₁, ha₂, h₁, h₂, rfl⟩ := href
  have hE : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict Q, IsEllipticMatrix 1 (1 + K.c0) (a ω x) := by
    filter_upwards [hEll] with ω hw
    filter_upwards [ae_mono (Measure.restrict_le_self (s := Q)) hw] with x hx
    refine ⟨one_pos, by linarith only [K.c0_pos], fun v => (hx v).1, fun v => ?_⟩
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hLam) hL)
      (vecNormSq_nonneg _)).trans (hx v).2
  have hEll' : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn Q (a ω) μ M) ∧
      IsCoarseGrained Q (a ω) (A ω) := by
    filter_upwards [hE, hA] with ω hw hMat
    exact ⟨⟨1, 1 + K.c0, Proofs.Contraction.ellipticOn_of_ae_ellipticMatrix
      (ha.comp measurable_prodMk_left) hw⟩, (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat⟩
  let i : Fin d := ⟨0, hd⟩
  have hA₁ : expectedMatrix A P (Sum.inl i) (Sum.inl i) = a₁ := by
    rw [expectedMatrix, Matrix.of_apply]
    simpa only [toBlocks₁₁, submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one]
      using congrFun (congrFun h₁ i) i
  have hA₂ : expectedMatrix A P (Sum.inr i) (Sum.inr i) = a₂ := by
    rw [expectedMatrix, Matrix.of_apply]
    simpa only [toBlocks₂₂, submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one]
      using congrFun (congrFun h₂ i) i
  have hdiag₁ : a₁ ≤ 1 + K.c0 := by
    rw [← hA₁]
    apply diagonal_bound_of_block_bound hQ.isOpen hQ.isBoundedDomain.isBounded hne hEll' hInt
    filter_upwards [hE] with ω hw
    filter_upwards [hw] with x hx
    have hB := (Proofs.Contraction.ellipticMatrix_sk_bounds K.c0_pos.le hx).2
    have hv := (Matrix.le_iff.mp hB).diag_nonneg (i := i)
    simpa [blockMatrix, Matrix.sub_apply] using hv
  have hdiag₂ : a₂ ≤ 1 := by
    rw [← hA₂]
    apply diagonal_bound_of_block_bound hQ.isOpen hQ.isBoundedDomain.isBounded hne hEll' hInt
    filter_upwards [hE] with ω hw
    filter_upwards [hw] with x hx
    have hB := Proofs.Contraction.nonsingInv_le_one_of_one_le
      (Proofs.Contraction.ellipticMatrix_sk_bounds K.c0_pos.le hx).1
    have hv := (Matrix.le_iff.mp hB).diag_nonneg (i := i)
    simpa [blockMatrix, Matrix.sub_apply] using hv
  have hSwap := (expected_coarseGrained_swapBound hQ.isOpen hQ.isBoundedDomain.isBounded hne
    hEll' hInt).2.2
  have hab : 1 ≤ a₁ * a₂ := by
    have h := hSwap (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1)
    rw [cgSwap_mulVec] at h
    simpa [hA₁, hA₂] using h
  have ha₁one : 1 ≤ a₁ := hab.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiag₂ ha₁.le)
  have hlow : 1 ≤ a₁ / a₂ := by
    rw [le_div_iff₀ ha₂, one_mul]
    exact hdiag₂.trans ha₁one
  have hu : a₁ / a₂ ≤ a₁ ^ 2 := by
    rw [div_le_iff₀ ha₂, pow_two, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hab ha₁.le
  refine ⟨?_, ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlow
  · exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq ha₁.le) |>.trans hdiag₁

end IsotropicDrift.Construction
