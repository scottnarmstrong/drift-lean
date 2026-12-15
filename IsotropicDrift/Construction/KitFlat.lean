/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill

/-!
# `l.flattening`(ii), mollifier rescaling and the Borel dependence of the fills (Section 8; Section 11)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### B5. l.flattening(ii): the current representative (Section 8; uses Section 11,
Section 15) -/

/-- The data of l.flattening with `C₁ = 3` (the only value used, Section 11): finitely many balls
`L_α` (labels: centre, radius `s_α`, generation `k_α`) with closures in `Ω`, balls of one
generation disjoint, and cutoffs `ζ_α` with `0 ≤ ζ_α ≤ 1`, Lipschitz, compactly supported in
`L_α`, `|∇ζ_α| ≤ C₁/s_α`, constant on every `L_α'` of smaller generation. We take
`K_α := {ζ_α = 1}` (Section 8: "without loss of generality"). -/
def FlatHyp (Ω : Set (PDE.Vec d)) (Ls : Set (Label d)) (ζ : Label d → PDE.Vec d → ℝ) : Prop :=
  IsOpen Ω ∧ Ls.Finite ∧ (∀ β ∈ Ls, 0 < β.radius ∧ closure (eBall β.center β.radius) ⊆ Ω) ∧
    (∀ β ∈ Ls, ∀ β' ∈ Ls, β ≠ β' → β.generation = β'.generation →
      Disjoint (eBall β.center β.radius) (eBall β'.center β'.radius)) ∧
    ∀ β ∈ Ls, (∀ x, 0 ≤ ζ β x ∧ ζ β x ≤ 1) ∧ (∃ Lip : NNReal, LipschitzWith Lip (ζ β)) ∧
      HasCompactSupport (ζ β) ∧ tsupport (ζ β) ⊆ eBall β.center β.radius ∧
      (∃ Dζ : PDE.Vec d → PDE.Vec d, VecMemLp ⊤ Set.univ Dζ ∧
        PDE.HasWeakGradientOn Set.univ (ζ β) Dζ ∧
        ∀ᵐ x ∂volume, PDE.vecEuclideanNorm (Dζ x) ≤ 3 / β.radius) ∧
      ∀ β' ∈ Ls, β'.generation < β.generation →
        ∃ c : ℝ, ∀ x ∈ eBall β'.center β'.radius, ζ β x = c

/-- `ω_α = ζ_α ∏_{k_α' > k_α} (1 - ζ_α')` (Section 8). -/
noncomputable def flatOmega (Ls : Set (Label d)) (ζ : Label d → PDE.Vec d → ℝ) (β : Label d)
    (x : PDE.Vec d) : ℝ :=
  ζ β x * ∏ᶠ (β' ∈ Ls) (_ : β.generation < β'.generation), (1 - ζ β' x)

/-- `Λ = Σ_α s_α ω_α` (Section 8). -/
noncomputable def flatLambda (Ls : Set (Label d)) (ζ : Label d → PDE.Vec d → ℝ) (x : PDE.Vec d) : ℝ :=
  ∑ᶠ β ∈ Ls, β.radius * flatOmega Ls ζ β x

/-- `K_𝒜 = ⋃ K_α = {some ζ_α = 1}`. (Section 8) -/
def flatK (Ls : Set (Label d)) (ζ : Label d → PDE.Vec d → ℝ) : Set (PDE.Vec d) :=
  ⋃ β ∈ Ls, {x | ζ β x = 1}

/-- **l.flattening(ii)** for the operator `qhat`, with `C = κ.C` (the dependence on `C₁` is
dropped: `C₁ = 3`). (Section 8) -/
def FlatSpec (κ : KitConstants d)
    (qhat : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
      (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ (Ω : Set (PDE.Vec d)) (Ls : Set (Label d)) (ζ : Label d → PDE.Vec d → ℝ), FlatHyp Ω Ls ζ →
    let dom : (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → Prop := fun q f =>
      VecMemLp 2 Ω q ∧ MemLp f 2 (volume.restrict Ω) ∧
        ∀ h : PDE.H10Function Ω, ∫ x in Ω, PDE.vecDot (q x) (h.grad x) = ∫ x in Ω, f x * h x
    (∀ q f, dom q f →
      VecMemLp 2 Ω (qhat Ω Ls ζ q f) ∧
      (∃ R : Label d → PDE.Vec d → PDE.Vec d,
        (∀ᵐ x ∂volume.restrict Ω, qhat Ω Ls ζ q f x - q x = ∑ᶠ β ∈ Ls, R β x) ∧
        ∀ β ∈ Ls, VecMemLp 2 Set.univ (R β) ∧
          (∀ x, x ∉ closure (eBall β.center β.radius) → R β x = 0) ∧
          ∀ v : PDE.H1Function (eBall β.center β.radius),
            ∫ x in eBall β.center β.radius, PDE.vecDot (R β x) (v.grad x) = 0) ∧
      ∀ E' : Set (PDE.Vec d), MeasurableSet E' → E' ⊆ Ω →
        (∀ β ∈ Ls, (eBall β.center β.radius ∩ E').Nonempty → eBall β.center β.radius ⊆ E') →
        vecLpNorm 2 E' (qhat Ω Ls ζ q f) ≤ ENNReal.ofReal κ.C *
          (vecLpNorm 2 (E' \ flatK Ls ζ) q + eLpNorm (flatLambda Ls ζ * f) 2 (volume.restrict E'))) ∧
    -- linear in `(q, f)`, determined by `f` and `q` off `K_𝒜`
    (∀ q f q' f' (c : ℝ), dom q f → dom q' f' →
      qhat Ω Ls ζ (fun x => q x + c • q' x) (fun x => f x + c * f' x) =ᵐ[volume.restrict Ω]
        fun x => qhat Ω Ls ζ q f x + c • qhat Ω Ls ζ q' f' x) ∧
    (∀ q f q' f', dom q f → dom q' f' → f =ᵐ[volume.restrict Ω] f' →
      q =ᵐ[volume.restrict (Ω \ flatK Ls ζ)] q' →
        qhat Ω Ls ζ q f =ᵐ[volume.restrict Ω] qhat Ω Ls ζ q' f')

/-! ### B6. The fixed bumps used outside Section 8 -/

/-- The Newtonian kernel `Γ(x) = |x|^{2-d} / (d (d-2) ω_d)`, `ω_d` the volume of the unit ball,
with `-ΔΓ = δ_0` (Section 11, `d ≥ 3`). -/
noncomputable def newtonKernel (d : ℕ) (x : PDE.Vec d) : ℝ :=
  PDE.vecEuclideanNorm x ^ (2 - (d : ℝ)) /
    ((d : ℝ) * ((d : ℝ) - 2) * (volume (eBall (0 : PDE.Vec d) 1)).toReal)

/-- The rescaled mollifier `Φ_S = S^{-d} Φ(·/S)` (Section 11). -/
noncomputable def mollifierScaled (Φ : PDE.Vec d → ℝ) (S : ℝ) (x : PDE.Vec d) : ℝ :=
  S ^ (-(d : ℝ)) * Φ (S⁻¹ • x)

/-- Borel dependence of the fills on the labels and the input (Section 8), including when the
component domain is determined by the labels (Section 8). The maps act on functions on `Ω` or `D`,
so the outputs are tested on subsets of `Ω` or `D` only. -/
def FillBorelSpec (p : ConstructionParams d)
    (Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ)
    (Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d)
    (ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ) : Prop :=
  ∀ n : ℕ,
    (∀ Ω : Set (PDE.Vec d),
      IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
        {a | FillHypI p n a.1 Ω ∧ FillDomPhi Ω (fun x => a.2 x ())}
        (fun a x _ => Ω.indicator (Φf a.1 Ω (fun y => a.2 y ())) x) ∧
      IsBorelIn (ι := Fin d) (MeasurableSpace.prod ballsSigma (fieldsSigma (Fin d)))
        {a | FillHypI p n a.1 Ω ∧ FillDomL Ω a.2}
        (fun a x => Ω.indicator (Lf a.1 Ω a.2) x) ∧
      IsBorelIn (ι := Fin d) (MeasurableSpace.prod ballsSigma (fieldsSigma (Fin d)))
        {a | FillHypI p n a.1 Ω ∧ FillDomL Ω a.2}
        (fun a x => Ω.indicator (Lsf a.1 Ω a.2) x)) ∧
    IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
      {a | let D := fillBalls a.1 3.6
        FillHypII p n a.1 D ∧ FillDomPhi D (fun x => a.2 x ())}
      (fun a x _ => (fillBalls a.1 3.6).indicator
        (ΦD a.1 (fillBalls a.1 3.6) (fun y => a.2 y ())) x) ∧
    (∀ U : Set (PDE.Vec d), IsFillWindow U →
      IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
        {a | let D := U ∩ fillBalls a.1 3.6
          FillHypII p n a.1 D ∧ FillDomPhi D (fun x => a.2 x ()) ∧
            FillIIInput a.1 D (fun x => a.2 x ())}
        (fun a x _ => (U ∩ fillBalls a.1 3.6).indicator
          (ΦD a.1 (U ∩ fillBalls a.1 3.6) (fun y => a.2 y ())) x))


end IsotropicDrift.Construction

end
