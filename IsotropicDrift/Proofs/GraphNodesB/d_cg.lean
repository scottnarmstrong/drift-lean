/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.CgBlock
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.CgEnergy
public import IsotropicDrift.Frozen.Defs.IsSolZero
public import IsotropicDrift.Frozen.Defs.VecPair
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.Minimizer
import IsotropicDrift.Foundations.CoarseGrainedMore.MinimizerLinearity

/-!
# Graph nodes `d.cg#data` and `e.cg.def`

Section 6: for `c` with symmetric part `s ≥ μ Id` and skew part `k`, the block field
`A_c` (`cgBlock`) satisfies `X · A_c X = |X₁|²_s + |s⁻¹(X₂ - k X₁)|²_s`
(`graphNodeB_d_cg_data`).  The spaces `L²_pot,0 = ∇H¹₀` and `L²_sol,0` are `PDE.H10Function`
gradients and `IsSolZero`.

Section 6 (the proof that `e.cg.def` defines `A(U; c)`): the integrand lies between two
positive multiples of `|X|²`, the minimizer exists, is unique and depends linearly on `P`, and
`e.cg.def` defines a symmetric matrix (`graphNodeB_e_cg_def`).  The statements hold on every
bounded open set.
-/

public section

open MeasureTheory Matrix PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Foundations

variable {d : ℕ}

/-- **`d.cg#data`** (Section 6): `X · A_c X = |X₁|²_s + |s⁻¹(X₂ - k X₁)|²_s`, where
`|y|²_s = y · s y`, for every matrix `c` whose symmetric part satisfies `s ≥ μ Id`, `μ > 0`. -/
theorem graphNodeB_d_cg_data {c : Mat d} {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ ξ : Vec d, μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart c) ξ))
    (X₁ X₂ : Vec d) :
    vec2 X₁ X₂ ⬝ᵥ (cgBlock c *ᵥ vec2 X₁ X₂) =
      X₁ ⬝ᵥ (symmPart c *ᵥ X₁) +
        ((symmPart c)⁻¹ *ᵥ (X₂ - skewPart c *ᵥ X₁)) ⬝ᵥ
          (symmPart c *ᵥ ((symmPart c)⁻¹ *ᵥ (X₂ - skewPart c *ᵥ X₁))) := by
  have hs := isUnit_det_symmPart hμ hell
  rw [vec2_eq_sumElim, cgBlock_eq_blockMatrix, dotProduct_blockMatrix_mulVec,
    mulVec_mulVec (X₂ - skewPart c *ᵥ X₁) (symmPart c), mul_nonsing_inv _ hs, one_mulVec]

/-- The integrand of `e.cg.def` lies between two positive multiples of `|X|²`. -/
theorem graphNodeB_cg_integrand_bounds {U : Set (Vec d)} {c : Vec d → Mat d}
    (h : IsCGData U c) :
    ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ ∀ᵐ x ∂volume.restrict U, ∀ X : Vec2 d,
      κ₁ * ∑ α, X α ^ 2 ≤ X ⬝ᵥ (cgBlock (c x) *ᵥ X) ∧
        X ⬝ᵥ (cgBlock (c x) *ᵥ X) ≤ κ₂ * ∑ α, X α ^ 2 := by
  obtain ⟨-, -, -, ⟨M, hM⟩, μ, hμ, hell⟩ := h
  refine ⟨μ / (1 + 2 * (d : ℝ) ^ 2 * M ^ 2), (1 + (d : ℝ) ^ 2 * M ^ 2) * (1 + 2 / μ),
    div_pos hμ (by positivity), mul_pos (by positivity)
      (add_pos one_pos (div_pos two_pos hμ)), ?_⟩
  filter_upwards [hM, hell] with x hxM hxe X
  have hc : ∀ i j, |c x i j| ≤ M := abs_apply_le_of_norm_matVecMul_le hxM
  rw [cgBlock_eq_blockMatrix]
  exact ⟨blockMatrix_coercive hμ hc hxe X, blockMatrix_quadratic_le hμ hc hxe X⟩

/-- **`e.cg.def`** (Section 6).  Under the hypotheses of `d.cg` (here on any bounded
open set), `A(U; c)` is the unique matrix satisfying `e.cg.def`; it is symmetric; for every
`P = (p, q)` the minimum is attained at an admissible field `(p + ∇φ, q + g)`; the minimizer is
unique a.e.; and it depends linearly on `P`. -/
theorem graphNodeB_e_cg_def {U : Set (Vec d)} {c : Vec d → Mat d} (h : IsCGData U c) :
    let A := coarseGrainedMatrix U c h
    let IsMin := fun (p q : Vec d) (φ : H10Function U) (g : Vec d → Vec d) =>
      IsSolZero U g ∧
        (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) =
          cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)
    (A.IsSymm ∧ IsCoarseGrainedMatrix U c A ∧
        ∀ B : Mat2 d, IsCoarseGrainedMatrix U c B → B = A) ∧
      (∀ p q : Vec d, ∃ (φ : H10Function U) (g : Vec d → Vec d), IsMin p q φ g) ∧
      (∀ (p q : Vec d) (φ φ' : H10Function U) (g g' : Vec d → Vec d),
        IsMin p q φ g → IsMin p q φ' g' →
          (∀ᵐ x ∂volume.restrict U, φ.grad x = φ'.grad x) ∧
            ∀ᵐ x ∂volume.restrict U, g x = g' x) ∧
      ∀ (p₁ q₁ p₂ q₂ : Vec d) (t : ℝ) (φ₁ φ₂ φ : H10Function U) (g₁ g₂ g : Vec d → Vec d),
        IsMin p₁ q₁ φ₁ g₁ → IsMin p₂ q₂ φ₂ g₂ → IsMin (p₁ + t • p₂) (q₁ + t • q₂) φ g →
          (∀ᵐ x ∂volume.restrict U, φ.grad x = φ₁.grad x + t • φ₂.grad x) ∧
            ∀ᵐ x ∂volume.restrict U, g x = g₁ x + t • g₂ x := by
  intro A IsMin
  have hspec := coarseGrainedMatrix_spec h
  have hA : IsCoarseGrained U c A := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hspec.1
  obtain ⟨hU, hUb, μ, M, hE⟩ := isCGData_iff_exists_ellipticOn.mp h
  have hmin : ∀ (p q : Vec d) (φ : H10Function U) (g : Vec d → Vec d), IsMin p q φ g →
      ∀ e ∈ cgEnergies U c p q,
        cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x) ≤ e := by
    intro p q φ g hφ e he
    rw [← hφ.2]
    exact (hA.2 p q).2 he
  refine ⟨⟨hA.1, hspec.1, hspec.2⟩, fun p q => ?_, ?_, ?_⟩
  · obtain ⟨φ, g, hg, he⟩ := (hA.2 p q).1
    exact ⟨φ, g, hg, he⟩
  · intro p q φ φ' g g' h1 h2
    rcases U.eq_empty_or_nonempty with hne | hne
    · subst hne
      simp
    exact minimizer_unique_ae_of_bounded_open hU hUb hne hE p q φ φ' h1.1 h2.1
      (hmin p q φ g h1) (hmin p q φ' g' h2)
  · intro p₁ q₁ p₂ q₂ t φ₁ φ₂ φ g₁ g₂ g h1 h2 h3
    rcases U.eq_empty_or_nonempty with hne | hne
    · subst hne
      simp
    exact minimizer_linear_ae_of_bounded_open hU hUb hne hE hA p₁ q₁ p₂ q₂ t φ₁ φ₂ φ
      h1.1 h2.1 h3.1 h1.2 h2.2 h3.2

end IsotropicDrift.GraphNodesB

end
