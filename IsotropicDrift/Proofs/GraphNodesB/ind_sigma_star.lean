/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.LambdaMax
public import IsotropicDrift.Frozen.Defs.BSigmaInvSqrt
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import Homogenization.Geometry.SignedPermutation
public import Mathlib.Analysis.Matrix.PosDef
import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.LambdaMax
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Proofs.RunExists.InitialReference

/-!
# Graph node `ind#sigma-star`

Section 3: if a symmetric positive definite `2d × 2d` matrix `X` is invariant under
conjugation by `diag(O, O)` for every signed permutation matrix `O`, then its diagonal blocks
are `ξ₁ Id` and `ξ₂ Id`, and the reference scalar `σ_*(X) = √(ξ₁/ξ₂)` minimizes
`σ ↦ λ_max(B_σ^{-1/2} X B_σ^{-1/2})`.  By stationarity and symmetry, the means
`𝔼 A(□_m; a)` have this form.

`σ_*(X)` is `Construction.IsReferenceScalar X σ`.  The existence of the reference scalar of the
means is stated under `Λ ≤ 1 + c₀`, as throughout Part II.
-/

public section

open MeasureTheory Matrix PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction IsotropicDrift.Foundations

variable {d : ℕ}

private theorem graphNodeB_bSigmaInvSqrt_eq_blockPow {σ : ℝ} (hσ : 0 < σ) :
    bSigmaInvSqrt (d := d) σ = blockPow σ (-1 / 2) := by
  unfold bSigmaInvSqrt blockPow
  rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_neg, Real.rpow_neg hσ.le]

/-- `λ_max Y` is the least upper bound of the quadratic form of a symmetric matrix `Y`. -/
private theorem graphNodeB_isLambdaMax_lambdaMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Y : Matrix ι ι ℝ} (hY : Y.IsSymm) : IsLambdaMax Y (lambdaMax Y) := by
  have hiff (r : ℝ) : (∀ v : ι → ℝ, v ⬝ᵥ Y *ᵥ v ≤ r * (v ⬝ᵥ v)) ↔ lambdaMax Y ≤ r := by
    rw [lambdaMax_le_iff hY]
    have hq (v : ι → ℝ) : v ⬝ᵥ ((r • (1 : Matrix ι ι ℝ) - Y) *ᵥ v) =
        r * (v ⬝ᵥ v) - v ⬝ᵥ Y *ᵥ v := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hsym : (r • (1 : Matrix ι ι ℝ) - Y).IsSymm :=
      (isSymm_one.smul r).sub hY
    constructor
    · intro h
      refine posSemidef_of_quadratic hsym fun v => ?_
      rw [hq]
      exact sub_nonneg.mpr (h v)
    · intro h v
      have h' := quadratic_of_posSemidef h v
      rw [hq] at h'
      exact sub_nonneg.mp h'
  exact ⟨(hiff _).mpr le_rfl, fun r hr => (hiff r).mp hr⟩

/-- The diagonal blocks of an invariant symmetric positive definite matrix are positive scalar
matrices, and its off-diagonal blocks are one scalar matrix. -/
theorem graphNodeB_invariant_blocks (hd : 0 < d) {X : Mat2 d} (hX : X.PosDef)
    (hinv : ∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O →
      diagBlock Oᵀ * X * diagBlock O = X) :
    ∃ ξ₁ μ ξ₂ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧
      X = fromBlocks (ξ₁ • (1 : Mat d)) (μ • 1) (μ • 1) (ξ₂ • 1) := by
  have hsymm : X.IsSymm := isHermitian_iff_isSymm.1 hX.isHermitian
  obtain ⟨a, μ, b, he⟩ := blockScalar_of_signedPermutation_invariant X hsymm hinv
  let i : Fin d := ⟨0, hd⟩
  have ha : 0 < a := by
    have h := hX.diag_pos (i := Sum.inl i)
    rw [he] at h
    simpa using h
  have hb : 0 < b := by
    have h := hX.diag_pos (i := Sum.inr i)
    rw [he] at h
    simpa using h
  exact ⟨a, μ, b, ha, hb, he⟩

/-- **`ind#sigma-star`** (Section 3).  For a symmetric positive definite `X` invariant
under conjugation by `diag(O, O)` for every signed permutation `O`: the diagonal blocks are
`ξ₁ Id` and `ξ₂ Id` with `ξ₁, ξ₂ > 0`, so `σ_*(X) = √(ξ₁/ξ₂)` is defined, and it minimizes
`σ ↦ λ_max(B_σ^{-1/2} X B_σ^{-1/2})` over `σ > 0`. -/
theorem graphNodeB_ind_sigma_star (hd : 0 < d) {X : Mat2 d} (hX : X.PosDef)
    (hinv : ∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O →
      diagBlock Oᵀ * X * diagBlock O = X) :
    ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ X.toBlocks₁₁ = ξ₁ • (1 : Mat d) ∧
      X.toBlocks₂₂ = ξ₂ • (1 : Mat d) ∧ IsReferenceScalar X (Real.sqrt (ξ₁ / ξ₂)) ∧
      0 < Real.sqrt (ξ₁ / ξ₂) ∧
      ∀ σ : ℝ, 0 < σ →
        lambdaMax (bSigmaInvSqrt (Real.sqrt (ξ₁ / ξ₂)) * X *
            bSigmaInvSqrt (Real.sqrt (ξ₁ / ξ₂))) ≤
          lambdaMax (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) := by
  obtain ⟨ξ₁, μ, ξ₂, h1, h2, he⟩ := graphNodeB_invariant_blocks hd hX hinv
  have : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, hd⟩⟩
  have hsymm : X.IsSymm := isHermitian_iff_isSymm.1 hX.isHermitian
  have hA : X.toBlocks₁₁ = ξ₁ • (1 : Mat d) := by
    rw [he, toBlocks_fromBlocks₁₁]
  have hB : X.toBlocks₂₂ = ξ₂ • (1 : Mat d) := by
    rw [he, toBlocks_fromBlocks₂₂]
  have hs : 0 < Real.sqrt (ξ₁ / ξ₂) := Real.sqrt_pos.2 (div_pos h1 h2)
  refine ⟨ξ₁, ξ₂, h1, h2, hA, hB, ⟨ξ₁, ξ₂, h1, h2, hA, hB, rfl⟩, hs, fun σ hσ => ?_⟩
  have hconj (τ : ℝ) : (bSigmaInvSqrt (d := d) τ * X * bSigmaInvSqrt τ).IsSymm := by
    have hS : (bSigmaInvSqrt (d := d) τ)ᵀ = bSigmaInvSqrt τ := by
      unfold bSigmaInvSqrt
      rw [fromBlocks_transpose]
      simp
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, hS, hsymm.eq, Matrix.mul_assoc]
  obtain ⟨hmax, hlow⟩ := sigma_star_minimizes hd h1 h2 (μ := μ) he
  have e1 : lambdaMax (bSigmaInvSqrt (Real.sqrt (ξ₁ / ξ₂)) * X *
      bSigmaInvSqrt (Real.sqrt (ξ₁ / ξ₂))) = Real.sqrt (ξ₁ * ξ₂) + |μ| := by
    have h := graphNodeB_isLambdaMax_lambdaMax (hconj (Real.sqrt (ξ₁ / ξ₂)))
    rw [graphNodeB_bSigmaInvSqrt_eq_blockPow hs] at h ⊢
    exact h.unique hmax
  rw [e1]
  refine hlow σ hσ _ ?_
  rw [← graphNodeB_bSigmaInvSqrt_eq_blockPow hσ]
  exact graphNodeB_isLambdaMax_lambdaMax (hconj σ)

/-- The means `𝔼 A(□_m; a)` have this form: under (A1), (A4) and (A2) with `Λ ≤ 1 + c₀`, the
mean coarse-grained matrix on `□_m` has a reference scalar (it exists, with positive scalar
diagonal blocks). -/
theorem graphNodeB_ind_sigma_star_means (hd : 3 ≤ d) (K : DimensionalConstants d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} (henv : IsRandomEnvironment a bs)
    (hsym : SignedPermutationSymmetry P a bs) (hEll : Ellipticity P 1 (1 + K.c0) a) (m : ℕ) :
    ∃ X : Mat2 d, IsMeanCoarseGrained P (triadicCube d m) a X ∧
      ∃ σ : ℝ, IsReferenceScalar X σ := by
  obtain ⟨σ, X, hX, hσ⟩ := existsrun_initialReference hd K henv hsym hEll m
  exact ⟨X, hX, σ, hσ⟩

end IsotropicDrift.GraphNodesB

end
