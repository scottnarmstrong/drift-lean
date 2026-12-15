/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.MatrixPerturbation
public import PDEFoundation.Sobolev.H1.Pairing
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Matrix facts for equations with rough coefficients

Facts used by Lemma `l.rough`(ii) (Section 6, proof of (ii)): a Euclidean operator
bound passes to the transpose; `c` close to `κ (1 + k₀)` means `κ⁻¹ (c - κ k₀)` close to
the identity; such fields map `L^p` gradients to `L^p` fluxes; and a constant
skew-symmetric matrix does not contribute to the weak equation, `∇ · k₀ ∇u = 0`.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal Matrix

variable {d : ℕ}

/-- A Euclidean operator bound is invariant under transposition. -/
theorem vecEuclideanNorm_matVecMul_transpose_le {M : Mat d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul M ξ) ≤ δ * vecEuclideanNorm ξ)
    (ξ : Vec d) :
    vecEuclideanNorm (matVecMul M.transpose ξ) ≤ δ * vecEuclideanNorm ξ := by
  set w := matVecMul M.transpose ξ with hw
  have hadj : vecNormSq w = vecDot ξ (matVecMul M w) := by
    change (M.transpose.mulVec ξ) ⬝ᵥ w = ξ ⬝ᵥ M.mulVec w
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hsq : vecEuclideanNorm w * vecEuclideanNorm w = vecNormSq w :=
    Real.mul_self_sqrt (vecNormSq_nonneg w)
  have hle : vecEuclideanNorm w * vecEuclideanNorm w ≤
      (δ * vecEuclideanNorm ξ) * vecEuclideanNorm w := by
    calc vecEuclideanNorm w * vecEuclideanNorm w
        = vecDot ξ (matVecMul M w) := hsq.trans hadj
      _ ≤ vecEuclideanNorm ξ * vecEuclideanNorm (matVecMul M w) :=
          (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
      _ ≤ vecEuclideanNorm ξ * (δ * vecEuclideanNorm w) :=
          mul_le_mul_of_nonneg_left (hM w) (vecEuclideanNorm_nonneg ξ)
      _ = (δ * vecEuclideanNorm ξ) * vecEuclideanNorm w := by ring
  rcases (vecEuclideanNorm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hδ (vecEuclideanNorm_nonneg ξ)
  · exact le_of_mul_le_mul_right hle hpos

/-- Entries of a matrix within distance `δ` of the identity are bounded by `1 + δ`. -/
theorem abs_entry_le_of_isMatrixPerturbationLE_one {M : Mat d} {δ : ℝ}
    (hM : IsMatrixPerturbationLE δ M 1) (i j : Fin d) : |M i j| ≤ 1 + δ := by
  have h := hM (Pi.single j 1)
  have hcol : matVecMul (M - 1) (Pi.single j 1) i = (M - 1 : Mat d) i j := by
    change (M - 1 : Mat d).mulVec (Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hone : vecEuclideanNorm (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    have : vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
      rw [vecNormSq_eq_sum_sq, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [vecEuclideanNorm, this, Real.sqrt_one]
  rw [hone, mul_one] at h
  have hentry : |(M - 1 : Mat d) i j| ≤ δ := by
    rw [← hcol]
    exact (Real.abs_le_sqrt (sq_apply_le_vecNormSq _ i)).trans h
  have hid : |(1 : Mat d) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hsplit : M i j = (M - 1 : Mat d) i j + (1 : Mat d) i j := by
    rw [Matrix.sub_apply, sub_add_cancel]
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith only [hentry, hid])

/-- A measurable field within distance `δ` of the identity maps `L^p` fields to `L^p`
fields. -/
theorem memLp_matVecMul_of_isMatrixPerturbationLE_one {μ : Measure (Vec d)} {p : ℝ≥0∞}
    {a : Vec d → Mat d} {δ : ℝ} {g : Vec d → Vec d}
    (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) μ)
    (hδ : ∀ᵐ x ∂μ, IsMatrixPerturbationLE δ (a x) 1)
    (hg : ∀ i, MemLp (fun x => g x i) p μ) (i : Fin d) :
    MemLp (fun x => matVecMul (a x) (g x) i) p μ := by
  have hsum : MemLp (fun x => ∑ j, a x i j * g x j) p μ := by
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    have htop : MemLp (fun x => a x i j) ∞ μ := by
      refine memLp_top_of_bound (ha i j) (1 + δ) ?_
      filter_upwards [hδ] with x hx
      exact abs_entry_le_of_isMatrixPerturbationLE_one hx i j
    exact htop.fun_mul (hg j)
  exact hsum

/-- If `M` is within `δ κ` of `κ (1 + k)`, then `κ⁻¹ (M - κ k)` is within `δ` of the
identity. -/
theorem isMatrixPerturbationLE_inv_smul {M k : Mat d} {δ κ : ℝ} (hκ : 0 < κ)
    (h : ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (M - κ • (1 + k)) ξ) ≤ δ * κ * vecEuclideanNorm ξ) :
    IsMatrixPerturbationLE δ (κ⁻¹ • (M - κ • k)) 1 := by
  intro ξ
  have hid : κ⁻¹ • (M - κ • k) - 1 = κ⁻¹ • (M - κ • (1 + k)) := by
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    abel
  have hsmul : matVecMul (κ⁻¹ • (M - κ • k) - 1) ξ =
      κ⁻¹ • matVecMul (M - κ • (1 + k)) ξ := by
    rw [hid]
    exact Matrix.smul_mulVec κ⁻¹ (M - κ • (1 + k)) ξ
  rw [hsmul, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hκ), inv_mul_le_iff₀ hκ,
    ← mul_assoc, mul_comm κ δ]
  exact h ξ

/-- Entries of `κ⁻¹ (c - κ k)` are measurable when `c` is. -/
theorem aestronglyMeasurable_inv_smul_entry {μ : Measure (Vec d)} {c : Vec d → Mat d}
    (hc : AEStronglyMeasurable c μ) (k : Mat d) (κ : ℝ) (i j : Fin d) :
    AEStronglyMeasurable (fun x => (κ⁻¹ • (c x - κ • k)) i j) μ := by
  have hcij : AEStronglyMeasurable (fun x => c x i j) μ :=
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hc
  exact (hcij.sub aestronglyMeasurable_const).const_smul κ⁻¹

/-- A measurable field close to `κ (1 + k)` maps `L^p` fields to `L^p` fields. -/
theorem memLp_matVecMul_of_close {μ : Measure (Vec d)} {p : ℝ≥0∞} {c : Vec d → Mat d}
    {k : Mat d} {δ κ : ℝ} {g : Vec d → Vec d} (hκ : 0 < κ)
    (hc : AEStronglyMeasurable c μ)
    (hclose : ∀ᵐ x ∂μ, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c x - κ • (1 + k)) ξ) ≤ δ * κ * vecEuclideanNorm ξ)
    (hg : ∀ i, MemLp (fun x => g x i) p μ) (i : Fin d) :
    MemLp (fun x => matVecMul (c x) (g x) i) p μ := by
  have ha : MemLp (fun x => matVecMul (κ⁻¹ • (c x - κ • k)) (g x) i) p μ :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one
      (aestronglyMeasurable_inv_smul_entry hc k κ)
      (hclose.mono fun _ hx => isMatrixPerturbationLE_inv_smul hκ hx) hg i
  have hk : MemLp (fun x => matVecMul k (g x) i) p μ := by
    simp only [matVecMul_apply]
    exact memLp_finsetSum Finset.univ fun j _ => (hg j).const_mul (k i j)
  refine ((ha.add hk).const_mul κ).ae_eq (Filter.Eventually.of_forall fun x => ?_)
  have hcx : c x = κ • (κ⁻¹ • (c x - κ • k) + k) := by
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, sub_add_cancel]
  have hmul : matVecMul (c x) (g x) =
      κ • (matVecMul (κ⁻¹ • (c x - κ • k)) (g x) + matVecMul k (g x)) := by
    change (c x).mulVec (g x) =
      κ • ((κ⁻¹ • (c x - κ • k)).mulVec (g x) + k.mulVec (g x))
    conv_lhs => rw [hcx]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec]
  exact (congrFun hmul i).symm

private theorem fderiv_fderiv_apply_comm {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v w : Vec d) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable (by simp) x
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  have key (z : Vec d) : fderiv ℝ (fun y => fderiv ℝ φ y z) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip z := by
    rw [fderiv_clm_apply hd (differentiableAt_const z)]
    simp
  rw [key, key]
  exact hsymm w v

/-- The weak equation does not see a constant skew-symmetric matrix. -/
theorem integral_vecDot_matVecMul_skew_eq_zero {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)]
    {k : Mat d} (hk : k.transpose = -k) (u : H1Function U) (φ : WeakTestFunction U) :
    ∫ x in U, vecDot (matVecMul k (u.grad x)) (φ.grad x) = 0 := by
  set I : Fin d → Fin d → ℝ := fun i j => ∫ x in U, u.grad x j * φ.grad x i with hI
  have hint (i j : Fin d) : Integrable (fun x => u.grad x j * φ.grad x i) (volumeOn U) :=
    integrableOn_mul_of_memL2On (u.gradMemL2 j) (φ.memLp_partialDeriv i 2)
  have hweak (i j : Fin d) : I i j =
      -∫ x in U, u.toFun x *
        fderiv ℝ (fun y => fderiv ℝ φ.toFun y (basisVec i)) x (basisVec j) := by
    have h := u.hasWeakGradient j (fun y => fderiv ℝ φ.toFun y (basisVec i))
      ((φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i))
      ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans φ.tsupport_subset)
    rw [h, neg_neg]
    rfl
  have hsymm (i j : Fin d) : I i j = I j i := by
    rw [hweak, hweak]
    refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    exact congrArg (u.toFun x * ·) (fderiv_fderiv_apply_comm φ.contDiff x _ _)
  have hexp : ∫ x in U, vecDot (matVecMul k (u.grad x)) (φ.grad x) =
      ∑ i, ∑ j, k i j * I i j := by
    have hpt (x : Vec d) : vecDot (matVecMul k (u.grad x)) (φ.grad x) =
        ∑ i, ∑ j, k i j * (u.grad x j * φ.grad x i) := by
      unfold vecDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matVecMul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint i j).const_mul (k i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul (k i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hskew (i j : Fin d) : k j i = -k i j := by
    have := congrFun (congrFun hk i) j
    simpa using this
  have hneg : ∑ i, ∑ j, k i j * I i j = -∑ i, ∑ j, k i j * I i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hskew i j, hsymm j i, neg_mul]
  rw [hexp]
  linarith only [hneg]

end IsotropicDrift.Foundations.RoughGradient
