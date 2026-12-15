/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.CubeCoeff
import IsotropicDrift.Foundations.RunObligations.HoleCovariance

/-!
# Pointwise facts for the stage reference scalar (Section 10)

Entry bounds for a positive semidefinite matrix below a multiple of `B_σ`, invariance of the
centred cube under signed permutations, and covariance of the stage cube coefficient on it.
-/

public section

open MeasureTheory Matrix Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem existsrun_quad_add {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (i j : ι) (t : ℝ) :
    (Pi.single i 1 + t • Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 + t • Pi.single j 1)) =
      A i i + 2 * t * A i j + t ^ 2 * A j j := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hA.apply i j]
  ring

/-- The entries of a symmetric positive semidefinite matrix with diagonal at most `C` are
bounded by `C`. -/
theorem existsrun_abs_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hpsd : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v)) {C : ℝ} (hdiag : ∀ i, A i i ≤ C)
    (i j : ι) : |A i j| ≤ C := by
  have h1 := hpsd (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have h2 := hpsd (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [existsrun_quad_add hA] at h1 h2
  have hi := hdiag i
  have hj := hdiag j
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hi, hj]

/-- The diagonal entries of `B_σ` are at most `σ + σ⁻¹`. -/
theorem existsrun_bSigma_diag_le {σ : ℝ} (hσ : 0 < σ) (i : Fin d ⊕ Fin d) :
    bSigma (d := d) σ i i ≤ σ + σ⁻¹ := by
  have h := inv_pos.mpr hσ
  cases i <;> simp only [bSigma, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] <;> linarith only [hσ, h]

private theorem existsrun_transpose_mulVec_mem {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) {r : ℝ} {x : PDE.Vec d}
    (hx : x ∈ cube (0 : PDE.Vec d) r) : Rᵀ *ᵥ x ∈ cube (0 : PDE.Vec d) r := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hR
  intro i _
  have hk : (Rᵀ *ᵥ x) i = s i * x (σ i) := by
    rw [mulVec, dotProduct, Finset.sum_eq_single (σ i)]
    · rw [transpose_apply, hσ, ite_eq_left rfl]
    · intro j _ hj
      rw [transpose_apply, hσ, ite_eq_right hj, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  obtain ⟨hl, hu⟩ := hx (σ i) (Set.mem_univ _)
  simp only [Pi.zero_apply, zero_sub, zero_add] at hl hu ⊢
  rw [hk]
  rcases hs i with h | h
  · rw [h, one_mul]
    exact ⟨hl, hu⟩
  · rw [h, neg_one_mul]
    exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- A signed permutation preserves the centred cubes. -/
theorem existsrun_mulVec_image_centredCube {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (r : ℝ) :
    (fun x => Rᵀ *ᵥ x) '' cube (0 : PDE.Vec d) r = cube 0 r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact existsrun_transpose_mulVec_mem hR hx
  · intro hy
    have h : (Rᵀ)ᵀ *ᵥ y ∈ cube (0 : PDE.Vec d) r :=
      existsrun_transpose_mulVec_mem hR.transpose hy
    rw [transpose_transpose] at h
    refine ⟨R *ᵥ y, h, ?_⟩
    change Rᵀ *ᵥ (R *ᵥ y) = y
    have h1 : Rᵀ * R = 1 := hR.transpose_mul_self
    rw [mulVec_mulVec, h1, one_mulVec]

/-- The stage cube coefficient of the centred cube for `ω^R` is the conjugate of the one for
`ω` (Section 10), given the covariance of the state. -/
theorem existsrun_cubeCoeff_perm {p : ConstructionParams d} {st : Realization d → State d}
    (hcov : IsPermCovariantState st) {n : ℕ} {ω : Realization d}
    (hgen : ∀ β ∈ (st ω).labels, β.generation ≤ n) {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (σ r : ℝ) :
    cubeCoeff p.K (holes p (st (ω.perm R)).labels) (st (ω.perm R)) (ω.perm R) σ
        (cube 0 r) =
      fun x => Rᵀ * cubeCoeff p.K (holes p (st ω).labels) (st ω) ω σ (cube 0 r) (R *ᵥ x) *
        R := by
  have hRR' : R * Rᵀ = 1 := hR.mul_transpose_self
  have hS := hcov R hR ω
  let e := (Homogenization.signedPermutationHomeomorph R hR).symm
  have he (u v : PDE.Vec d) :
      PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) := by
    change Real.sqrt (dotProduct (Rᵀ *ᵥ u - Rᵀ *ᵥ v) (Rᵀ *ᵥ u - Rᵀ *ᵥ v)) =
      Real.sqrt (dotProduct (u - v) (u - v))
    rw [← Matrix.mulVec_sub, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
  have hholes : holes p (st (ω.perm R)).labels =
      (fun h : Hole d => (⟨PDE.matVecMul Rᵀ '' h.carrier,
        PDE.matVecMul Rᵀ h.rootCenter, h.rootRadius⟩ : Hole d)) '' holes p (st ω).labels := by
    have hl : (st (ω.perm R)).labels = mapLabel e '' (st ω).labels := hS.2.2.1
    unfold holes
    rw [hl, holeSet_image e he _ n hgen]
    rfl
  have h := cubeCoeff_perm p.K (holes p (st ω).labels) (st ω) ω σ (cube 0 r) R hR
  rw [← hholes, show PDE.matVecMul Rᵀ '' cube (0 : PDE.Vec d) r = cube 0 r from
    existsrun_mulVec_image_centredCube hR r] at h
  refine Eq.trans ?_ h
  obtain ⟨hρ, hh, hl, hp⟩ := hS
  unfold cubeCoeff State.coeff
  rw [hρ, hh, hl, hp]

end IsotropicDrift.Construction

end
