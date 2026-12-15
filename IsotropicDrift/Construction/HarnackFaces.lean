/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Construction.Fixed
public import PDEFoundation.Sobolev.W1p.Local
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Ambient.Matrix

/-!
# Objects for `t.harnack` (Section 4) and `p.faces` (Section 8)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Statements on these objects from Sections 4, 8 and 9 -/

/-- `a` is near the identity off `Kset` on `Ω` (`d.obstacle`(d), Section 8): `a ∈ L^∞(Ω)`,
`s_a ≥ c Id` on `Ω` for some `c > 0`, and `|a - Id| ≤ 2 c_eff` a.e. on `Ω ∖ Kset`. -/
def IsNearIdentityOff (cEff : ℝ) (Ω Kset : Set (PDE.Vec d)) (a : PDE.Vec d → PDE.Mat d) : Prop :=
  AEStronglyMeasurable a (volume.restrict Ω) ∧
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (a x) ξ) ≤ M * PDE.vecEuclideanNorm ξ) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : PDE.Vec d,
      c * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ)) ∧
    ∀ᵐ x ∂volume.restrict (Ω \ Kset), ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (a x - 1) ξ) ≤ 2 * cEff * PDE.vecEuclideanNorm ξ

/-- The linear skew potential `L_q(t) = (t ⊗ q - q ⊗ t)/(d - 1)` in p.faces(i)
(Section 8), with the column divergence convention. -/
noncomputable def faceSkew (q t : PDE.Vec d) : PDE.Mat d :=
  fun i j => (t i * q j - q i * t j) / ((d : ℝ) - 1)

/-- The quantifier prefix of `p.faces` (Section 8): a cube `Q = y + h□₀`, labels `I_Q ⊆ ℋ` with
`B_{R_sep r̃}(x) ⊆ Q`, an admissible pair `K₁ ⊆ K₂` (`d.obstacle`(b), Section 8) built on the list
`(x_β, ρ_β)`, `r̃_β ≤ ρ_β ≤ 2 C_rad r̃_β`, and `a` near the identity off `K₁` on `Q`. -/
def ForFacePairs (d : ℕ)
    (Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Set (PDE.Vec d) →
      Set (Label d) → Set (PDE.Vec d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Mat d) → Prop) :
    Prop :=
  ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
    IsAdmissibleHierarchy S n H → ∀ (y : PDE.Vec d) (h : ℝ), 0 < h → ∀ IQ ⊆ H,
    (∀ β ∈ IQ, eBall β.center (K.rSep * β.radius) ⊆ cube y h) →
    ∀ ρ : Label d → ℝ, (∀ β ∈ IQ, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius) →
    ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
    ∀ a : PDE.Vec d → PDE.Mat d,
    IsNearIdentityOff K.cEff (cube y h)
      (closure (fixedObstacle t₁ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))) a →
    Ψ K α S (cube y h) IQ
      (closure (fixedObstacle t₁ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ)))
      (closure (fixedObstacle t₂ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))) a


end IsotropicDrift.Construction

end
