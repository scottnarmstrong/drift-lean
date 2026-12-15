/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import IsotropicDrift.Foundations.SolutionOperators.Duality

/-!
# The local factor `h_z`: existence and uniqueness (Section 15)

Lemma `l.rough`(i), last sentence, with `c = a` and `e = b` on `B_z`: the problem
`h ∈ 1 + H¹₀(B_z)`, `∇·(aᵗ∇h + h b) = 0` is uniquely solvable. The coefficient enters through
measurability and the bound `|a - Id| ≤ c ≤ 1/2`, which holds in the realization space when the
ellipticity contrast is small.
-/

public section

open PDE MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- A matrix within `c` of the identity has operator bound `1 + c` and coercivity `1 - c`. -/
theorem localFactor_matrix_bounds {A : Mat d} {c : ℝ} (hc : c ≤ 1 / 2)
    (h : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (A - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (ξ : Vec d) :
    vecEuclideanNorm (matVecMul A ξ) ≤ 2 * vecEuclideanNorm ξ ∧
      1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul A ξ) := by
  have hsplit : matVecMul A ξ = ξ + matVecMul (A - 1) ξ := by
    change A *ᵥ ξ = ξ + (A - 1) *ᵥ ξ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hsmall : vecEuclideanNorm (matVecMul (A - 1) ξ) ≤ 1 / 2 * vecEuclideanNorm ξ :=
    (h ξ).trans (mul_le_mul_of_nonneg_right hc (vecEuclideanNorm_nonneg _))
  constructor
  · rw [hsplit]
    have h₁ := vecEuclideanNorm_add_le ξ (matVecMul (A - 1) ξ)
    linarith only [h₁, hsmall, vecEuclideanNorm_nonneg ξ]
  · have hadd : vecDot ξ (matVecMul A ξ) = vecNormSq ξ + vecDot ξ (matVecMul (A - 1) ξ) := by
      rw [hsplit]
      simp only [vecNormSq, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have habs : |vecDot ξ (matVecMul (A - 1) ξ)| ≤ 1 / 2 * vecNormSq ξ := by
      refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
      rw [← vecEuclideanNorm_sq, pow_two]
      exact (mul_le_mul_of_nonneg_left hsmall (vecEuclideanNorm_nonneg ξ)).trans_eq (by ring)
    rw [hadd]
    linarith only [(abs_le.mp habs).1]

/-- The transpose has the same Euclidean operator bound. -/
theorem localFactor_transpose_bound {A : Mat d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul A ξ) ≤ B * vecEuclideanNorm ξ) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul A.transpose ξ) ≤ B * vecEuclideanNorm ξ := by
  set η := matVecMul A.transpose ξ with hη
  have hsq : vecEuclideanNorm η * vecEuclideanNorm η = vecDot η (matVecMul A.transpose ξ) := by
    rw [← pow_two, vecEuclideanNorm_sq, ← hη]
    rfl
  have hadj : vecDot η (matVecMul A.transpose ξ) = vecDot ξ (matVecMul A η) :=
    Matrix.dotProduct_transpose_mulVec A η ξ
  have hle : vecEuclideanNorm η * vecEuclideanNorm η ≤
      (B * vecEuclideanNorm ξ) * vecEuclideanNorm η := by
    rw [hsq, hadj]
    refine (le_abs_self _).trans ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (h η) (vecEuclideanNorm_nonneg _)).trans_eq (by ring)
  rcases (vecEuclideanNorm_nonneg η).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hB (vecEuclideanNorm_nonneg _)
  · exact le_of_mul_le_mul_right hle h0

/-- The near-identity bound on `U` gives a bounded coercive coefficient field. -/
theorem localFactor_isBoundedCoercive {U : Set (Vec d)} {a : CoeffField d} {c : ℝ}
    (hc : c ≤ 1 / 2) (ha : AEStronglyMeasurable a (volume.restrict U))
    (hnear : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ) :
    IsBoundedCoercive a U (1 / 2) (max 2 0) :=
  isBoundedCoercive_of ha
    (hnear.mono fun _ hx ξ => (localFactor_matrix_bounds hc hx ξ).1)
    (hnear.mono fun _ hx ξ => (localFactor_matrix_bounds hc hx ξ).2)

/-- In the realization space with small contrast the coefficient is near the identity
(Section 15, `d.induction`). -/
theorem localFactor_near_identity {ω : Realization d} {Lam c : ℝ}
    (hω : InRealizationSpace Lam ω) (h1 : 1 ≤ Lam) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hLam : Lam ≤ 1 + c ^ 2 / 16) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (ω.a x - 1) ξ) ≤ c * vecEuclideanNorm ξ := by
  filter_upwards [ae_contrast hω h1 hc hLam hc1] with x hx ξ
  exact (hx ξ).trans (mul_le_mul_of_nonneg_right (by linarith only [hc])
    (vecEuclideanNorm_nonneg _))

/-- **Step (1)** (Section 15, Lemma `l.rough`(i)): the problem for `h_z` is uniquely
solvable on any bounded open set. -/
theorem localFactor_uniquelySolvable (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {a : CoeffField d} {b : Vec d → Vec d} {c : ℝ}
    (hc : c ≤ 1 / 2) (ha : AEStronglyMeasurable a (volume.restrict U))
    (hnear : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) :
    UniquelySolvable (IsUnitAdjointSolution U a b) :=
  existsUnique_adjointSol hd hU hUb ha (κ := 1 / 2) (M := 2) (by norm_num)
    (hnear.mono fun _ hx ξ => (localFactor_matrix_bounds hc hx ξ).1)
    (hnear.mono fun _ hx ξ => (localFactor_matrix_bounds hc hx ξ).2) hb

/-- A solution of the `h_z` problem has unit trace and solves the adjoint equation in the
separated form. -/
theorem localFactor_adjointSol_of_isUnit (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {a : CoeffField d} {b : Vec d → Vec d} {κ M : ℝ}
    (ha : IsBoundedCoercive a U κ M) (hb : MemDriftLpOn U b) {u : H1Function U}
    (hu : IsUnitAdjointSolution U a b u) :
    (∃ z : H10Function U, (∀ᵐ x ∂volume.restrict U, u.toFun x - 1 = z.toFun x) ∧
      ∀ᵐ x ∂volume.restrict U, u.grad x = z.grad x) ∧ IsWeakAdjointSol a b U u :=
  ⟨hu.1, SolutionOperators.isWeakAdjointSol_of_unitTrace_flux hd hU hUb ha hb hu.1
    fun φ => (hu.2 φ).2⟩

/-- Conversely the separated form gives the single-flux formulation. -/
theorem localFactor_isUnit_of_adjointSol {U : Set (Vec d)} {a : CoeffField d}
    {b : Vec d → Vec d} {u : H1Function U}
    (htrace : ∃ z : H10Function U, (∀ᵐ x ∂volume.restrict U, u.toFun x - 1 = z.toFun x) ∧
      ∀ᵐ x ∂volume.restrict U, u.grad x = z.grad x) (hu : IsWeakAdjointSol a b U u) :
    IsUnitAdjointSolution U a b u := by
  refine ⟨htrace, fun φ => ?_⟩
  obtain ⟨h₁, h₂, heq⟩ := hu φ
  have hsplit : (fun x => vecDot (matVecMul (a x).transpose (u.grad x) + u.toFun x • b x)
        (φ.grad x)) = fun x => vecDot (matVecMul (a x).transpose (u.grad x)) (φ.grad x) +
          vecDot (b x) (φ.grad x) * u x := by
    funext x
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  exact ⟨h₁.add h₂, (integral_add h₁ h₂).trans heq⟩

end IsotropicDrift.LocalFactor
