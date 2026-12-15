/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMeas.FrozenMatrix
public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
public import IsotropicDrift.Proofs.Contraction.CoefficientBounds
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.StageZero.CoarseBounds
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Coarse-grained expectations for the small-contrast field

The trial fields give the two different diagonal bounds in Section 10.
Invariance and the swap inequality pass to the expectation.
-/

public section

open PDE MeasureTheory Matrix Set
open scoped MatrixOrder

namespace IsotropicDrift.Proofs.Contraction

open Foundations
open Foundations.PoincareForms

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {c : Ω → CoeffField d} {c₀ : ℝ}

theorem cube_nonempty (z : Vec d) {R : ℝ} (hR : 0 < R) : (cube z R).Nonempty := by
  rw [cube_eq_metric_ball z hR]
  exact ⟨z, Metric.mem_ball_self (half_pos hR)⟩

/-- Each realization admits the `Frozen` coarse-grained matrix on any cube. -/
theorem cube_cgData (hm : Measurable (Function.uncurry c))
    (he : ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c ω x))
    (z : Vec d) (R : ℝ) (ω : Ω) : IsCGData (cube z R) (c ω) := by
  have hdom := isOpenBoundedConvexDomain_cube z R
  exact isCGData_iff_exists_ellipticOn.mpr ⟨hdom.isOpen, hdom.isBoundedDomain.isBounded,
    1, 1 + c₀, ellipticOn_of_ae_ellipticMatrix (hm.comp (measurable_const.prodMk measurable_id))
      ((he ω).filter_mono (ae_mono Measure.restrict_le_self))⟩

/-- Entrywise integrability on any cube from the constant-trial contrast bound. -/
theorem integrable_coarseGrainedMatrix_cube (hm : Measurable (Function.uncurry c))
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (he : ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c ω x))
    (z : Vec d) {R : ℝ} (hR : 0 < R) (h : ∀ ω, IsCGData (cube z R) (c ω)) :
    ∀ i j, Integrable (fun ω => coarseGrainedMatrix _ _ (h ω) i j) P := by
  let U := cube z R
  let A := fun ω => coarseGrainedMatrix U (c ω) (h ω)
  have hdom := isOpenBoundedConvexDomain_cube z R
  have henv : IsRandomEnvironment c (fun _ _ _ => 0) := ⟨hm, fun _ => measurable_const⟩
  have hmeas : Measurable A :=
    (measurable_coarseGrainedMatrix_fieldSigma 0 hdom.isOpen hdom.isBoundedDomain.isBounded h).mono
      (fieldSigma_le henv 0 U) le_rfl
  intro i j
  have hmi := (hmeas.eval_matrix (i := i) (j := j)).sub
    (measurable_const (a := (1 : Mat2 d) i j))
  have hi : Integrable (fun ω => (A ω - 1) i j) P :=
    Integrable.of_bound hmi.aestronglyMeasurable (3 * Real.sqrt c₀)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        have hae := (he ω).filter_mono (ae_mono (Measure.restrict_le_self (s := U)))
        exact abs_apply_le_of_opNormLE
          (StageZero.coarse_bounds (h ω) (cube_nonempty z hR) hc₀ hc₁
            (hae.mono fun _ => ellipticMatrix_sk_bounds hc₀)).2.2 i j)
  convert hi.add (integrable_const ((1 : Mat2 d) i j)) using 1
  funext ω
  exact (sub_add_cancel (A ω i j) ((1 : Mat2 d) i j)).symm

private theorem transpose_mulVec_image_cube {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (r : ℝ) :
    (fun x => Rᵀ *ᵥ x) '' cube 0 r = cube 0 r := by
  have hmem (x : Vec d) : Rᵀ *ᵥ x ∈ cube 0 r ↔ x ∈ cube 0 r := by
    obtain ⟨σ, s, hs, hσ⟩ := hR
    have hcoord (i : Fin d) : (Rᵀ *ᵥ x) i = s i * x (σ i) := by
      rw [mulVec, dotProduct, Finset.sum_eq_single (σ i)]
      · rw [transpose_apply, hσ, ite_eq_left rfl]
      · intro j _ hj
        rw [transpose_apply, hσ, ite_eq_right hj, zero_mul]
      · exact fun hi => (hi (Finset.mem_univ _)).elim
    change (∀ i ∈ Set.univ, (0 : ℝ) - r / 2 < (Rᵀ *ᵥ x) i ∧
      (Rᵀ *ᵥ x) i < 0 + r / 2) ↔ (∀ i ∈ Set.univ, (0 : ℝ) - r / 2 < x i ∧ x i < 0 + r / 2)
    simp only [Set.mem_univ, true_implies, zero_sub, zero_add, hcoord]
    refine Iff.trans ?_ (σ.surjective.forall (p := fun j => -(r / 2) < x j ∧ x j < r / 2).symm)
    apply forall_congr'
    intro i
    rcases hs i with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul]
      constructor <;> rintro ⟨hl, hu⟩ <;>
        exact ⟨by linarith only [hu], by linarith only [hl]⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · intro hy
    have he : Rᵀ *ᵥ (R *ᵥ y) = y := by
      have hI : Rᵀ * R = 1 := hR.transpose_mul_self
      rw [mulVec_mulVec, hI, one_mulVec]
    exact ⟨R *ᵥ y, (hmem _).1 (he.symm ▸ hy), he⟩

omit [IsProbabilityMeasure P] in
/-- Covariance of the mean on a centered cube under signed permutations. -/
theorem expected_cube_conj (hm : Measurable (Function.uncurry c))
    (hsym : SignedPermutationSymmetry P c (fun _ _ _ => 0)) (r : ℝ)
    (h : ∀ ω, IsCGData (cube 0 r) (c ω)) :
    let X := expectedMatrix (fun ω => coarseGrainedMatrix _ _ (h ω)) P
    ∀ R : Mat d, Homogenization.IsSignedPermutationMatrix R →
      diagBlock Rᵀ * X * diagBlock R = X := by
  intro X R hR
  have hdom := isOpenBoundedConvexDomain_cube (0 : Vec d) r
  exact (expectedMatrix_coarseGrainedMatrix_conj P ⟨hm, fun _ => measurable_const⟩ hsym
    hdom.isOpen hdom.isBoundedDomain.isBounded h hR (transpose_mulVec_image_cube hR r)).symm

omit [IsProbabilityMeasure P] in
/-- Signed-permutation invariance gives the scalar blocks of the mean. -/
theorem expected_cube_scalarBlocks (hm : Measurable (Function.uncurry c))
    (hsym : SignedPermutationSymmetry P c (fun _ _ _ => 0)) (r : ℝ)
    (h : ∀ ω, IsCGData (cube 0 r) (c ω)) :
    ∃ a b m : ℝ,
      expectedMatrix (fun ω => coarseGrainedMatrix _ _ (h ω)) P = scalarBlocks a b m := by
  have hdom := isOpenBoundedConvexDomain_cube (0 : Vec d) r
  obtain ⟨a, m, b, he⟩ := expectedMatrix_coarseGrainedMatrix_blockScalar P
    ⟨hm, fun _ => measurable_const⟩ hsym hdom.isOpen hdom.isBoundedDomain.isBounded h
    (fun _ hR => transpose_mulVec_image_cube hR r)
  exact ⟨a, b, m, he⟩

/-- Inversion and diagonal bounds of the mean on a centered cube. -/
theorem expected_cube_bounds (hd : 0 < d) (hc₀ : 0 ≤ c₀)
    (he : ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c ω x))
    {r : ℝ} (hr : 0 < r) (h : ∀ ω, IsCGData (cube 0 r) (c ω))
    (hi : ∀ i j, Integrable (fun ω => coarseGrainedMatrix _ _ (h ω) i j) P)
    {a b m : ℝ} (hX : expectedMatrix (fun ω => coarseGrainedMatrix _ _ (h ω)) P = scalarBlocks a b m) :
    (scalarBlocks (d := d) a b m).PosDef ∧ SwapBound (scalarBlocks (d := d) a b m) ∧
      a ≤ 1 + c₀ ∧ b ≤ 1 := by
  let U := cube (0 : Vec d) r
  let A := fun ω => coarseGrainedMatrix U (c ω) (h ω)
  have hdom := isOpenBoundedConvexDomain_cube (0 : Vec d) r
  have ho := hdom.isOpen
  have hUb := hdom.isBoundedDomain.isBounded
  have hne := cube_nonempty (0 : Vec d) hr
  have hA (ω : Ω) : (∃ μ M, EllipticOn U (c ω) μ M) ∧ IsCoarseGrained U (c ω) (A ω) :=
    ⟨(isCGData_iff_exists_ellipticOn.mp (h ω)).2.2,
      (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (h ω)).1⟩
  obtain ⟨hSym, hNN, hSwap⟩ := expected_coarseGrained_swapBound ho hUb hne
    (Filter.Eventually.of_forall hA) hi
  have hPD := hSwap.posDef hSym hNN
  rw [hX] at hPD hSwap
  have diag_bound (j : Fin d ⊕ Fin d) (B : ℝ)
      (hB : ∀ ω, ∀ᵐ x ∂volume.restrict U, blockMatrix (c ω x) j j ≤ B) :
      expectedMatrix A P j j ≤ B := by
    have hbound (ω : Ω) : A ω j j ≤ B := by
      obtain ⟨⟨_, _, hell⟩, hAw⟩ := hA ω
      have htrial := StageZero.coarse_quadratic_le_of_ae_le ho hUb hne hell hAw (Pi.single j 1)
        ((hB ω).mono fun x hx => by simpa using hx)
      simpa using htrial
    change (∫ ω, A ω j j ∂P) ≤ B
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hi j j) (integrable_const B) hbound
  let i : Fin d := ⟨0, hd⟩
  have hre (ω : Ω) := (he ω).filter_mono (ae_mono (Measure.restrict_le_self (s := U)))
  refine ⟨hPD, hSwap, ?_, ?_⟩
  · have he₁ := diag_bound (Sum.inl i) (1 + c₀) fun ω => (hre ω).mono fun x hx => by
      have hp := (Matrix.le_iff.mp (ellipticMatrix_sk_bounds hc₀ hx).2).diag_nonneg (i := i)
      simpa [blockMatrix, Matrix.sub_apply] using hp
    simpa [A, U, hX, scalarBlocks] using he₁
  · have he₂ := diag_bound (Sum.inr i) 1 fun ω => (hre ω).mono fun x hx => by
      have hp := (Matrix.le_iff.mp
        (nonsingInv_le_one_of_one_le (ellipticMatrix_sk_bounds hc₀ hx).1)).diag_nonneg (i := i)
      simpa [blockMatrix, Matrix.sub_apply] using hp
    simpa [A, U, hX, scalarBlocks] using he₂

end IsotropicDrift.Proofs.Contraction

end
