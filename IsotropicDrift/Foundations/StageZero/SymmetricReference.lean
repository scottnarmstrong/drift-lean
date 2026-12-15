/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.StageZero.Reference
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.FrozenMatrix
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # The reference bounds for an isotropic environment -/

public section

open MeasureTheory Matrix
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

private theorem transpose_mulVec_mem_cube {d : ℕ} {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) (r : ℝ) :
    Rᵀ *ᵥ x ∈ cube 0 r ↔ x ∈ cube 0 r := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hR
  have hcoord (i : Fin d) : (Rᵀ *ᵥ x) i = s i * x (σ i) := by
    rw [mulVec, dotProduct, Finset.sum_eq_single (σ i)]
    · rw [transpose_apply, hσ, ite_eq_left rfl]
    · intro j _ hj
      rw [transpose_apply, hσ, ite_eq_right hj, zero_mul]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  change (∀ i ∈ Set.univ, (0 : ℝ) - r / 2 < (Rᵀ *ᵥ x) i ∧
    (Rᵀ *ᵥ x) i < 0 + r / 2) ↔ (∀ i ∈ Set.univ, (0 : ℝ) - r / 2 < x i ∧ x i < 0 + r / 2)
  simp only [Set.mem_univ, true_imp_iff, zero_sub, zero_add, hcoord]
  refine Iff.trans ?_ (σ.surjective.forall (p := fun j => -(r / 2) < x j ∧ x j < r / 2).symm)
  apply forall_congr'
  intro i
  rcases hs i with h | h
  · rw [h, one_mul]
  · rw [h, neg_one_mul]
    constructor <;> rintro ⟨hl, hu⟩ <;>
      exact ⟨by linarith only [hu], by linarith only [hl]⟩

private theorem transpose_mulVec_image_cube {d : ℕ} {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (r : ℝ) :
    (fun x => Rᵀ *ᵥ x) '' cube 0 r = cube 0 r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (transpose_mulVec_mem_cube hR x r).2 hx
  · intro hy
    have he : Rᵀ *ᵥ (R *ᵥ y) = y := by
      rw [mulVec_mulVec, signedPermutation_transpose_mul_self hR, one_mulVec]
    exact ⟨R *ᵥ y, (transpose_mulVec_mem_cube hR _ r).1 (he.symm ▸ hy), he⟩

/-- The H3 scalar bounds of Section 10 on the expected matrix of
the origin-centered triadic cube of stage zero. The scalar blocks follow from
signed-permutation symmetry, and the diagonal bounds and normalized inversion
are supplied by expected_reference_bounds. -/
theorem reference_scalar_bounds {d : ℕ} (hd : 3 ≤ d) (K : DimensionalConstants d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    (m₀ : ℕ) (h : ∀ ω, IsCGData (cube 0 ((3 : ℝ) ^ m₀)) (a ω))
    (ha : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 1 ≤ PDE.symmPart (a ω x) ∧
      PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
        PDE.skewPart (a ω x) ≤ (1 + K.c0) • 1) :
    ∃ ξ₁ ξ₂ μ : ℝ, expectedMatrix (fun ω => coarseGrainedMatrix _ _ (h ω)) P =
      scalarBlocks ξ₁ ξ₂ μ ∧
      let σ := Real.sqrt (ξ₁ / ξ₂)
      1 ≤ ξ₂⁻¹ ∧ ξ₂⁻¹ ≤ σ ∧ σ ≤ ξ₁ ∧ ξ₁ ≤ 1 + K.c0 ∧
        |σ - 1| ≤ K.c0 ∧ K.c0 ≤ 2 * K.cEff := by
  let U := cube (0 : PDE.Vec d) ((3 : ℝ) ^ m₀)
  let A (ω : Ω) := coarseGrainedMatrix U (a ω) (h ω)
  have hU := h (Classical.choice (nonempty_of_isProbabilityMeasure P))
  have hne : U.Nonempty := ⟨0, fun _ _ => by
    have hr : 0 < (3 : ℝ) ^ m₀ := by positivity
    exact ⟨by linarith only [hr], by linarith only [hr]⟩⟩
  have hrest := ha.mono fun _ hh => hh.filter_mono (ae_mono (Measure.restrict_le_self (s := U)))
  have hmeas : Measurable A :=
    (measurable_coarseGrainedMatrix_fieldSigma 0 hU.1 hU.2.1 h).mono (fieldSigma_le henv 0 U) le_rfl
  have hInt (i j : Fin d ⊕ Fin d) : Integrable (fun ω => A ω i j) P := by
    have hmi := (hmeas.eval_matrix (i := i) (j := j)).sub
      (measurable_const (a := (1 : Mat2 d) i j))
    have hi : Integrable (fun ω => (A ω - 1) i j) P :=
      Integrable.of_bound hmi.aestronglyMeasurable (3 * Real.sqrt K.c0)
        (hrest.mono fun ω hw => by
          rw [Real.norm_eq_abs]
          exact abs_apply_le_of_opNormLE
            (coarse_bounds (h ω) hne K.c0_pos.le (K.c0_le.trans (by norm_num)) hw).2.2 i j)
    convert hi.add (integrable_const ((1 : Mat2 d) i j)) using 1
    funext ω
    exact (sub_add_cancel (A ω i j) ((1 : Mat2 d) i j)).symm
  obtain ⟨ξ₁, μ, ξ₂, hX⟩ := expectedMatrix_coarseGrainedMatrix_blockScalar P henv hsym
    hU.1 hU.2.1 h (fun _ hR => transpose_mulVec_image_cube hR _)
  have hA : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn U (a ω) μ M) ∧ IsCoarseGrained U (a ω) (A ω) :=
    Filter.Eventually.of_forall fun ω =>
      ⟨(isCGData_iff_exists_ellipticOn.mp (h ω)).2.2,
        (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (h ω)).1⟩
  exact ⟨ξ₁, ξ₂, μ, hX, expected_reference_bounds (by omega) K P hU.1 hU.2.1 hne
    hA hInt hrest hX⟩

end IsotropicDrift.StageZero
