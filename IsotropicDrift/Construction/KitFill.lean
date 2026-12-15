/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle

/-!
# `p.fill`: scalar fills near the holes (Section 8)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### B3. p.fill: scalar fills near the holes (Section 8; uses Section 11 (via l.patch), Section 11, Section 12, Section 15) -/

/-- `H_I(c) = ⋃_{β∈I} B_{c r̂_β}(x_β)`, `r̂_β = C_rad r̃_β` (Section 8). -/
def fillBalls (I : Set (Label d)) (c : ℝ) : Set (PDE.Vec d) :=
  ⋃ β ∈ I, eBall β.center (c * (cRad d * β.radius))

/-- The hypotheses of p.fill(i): `I` finite, in an admissible hierarchy at stage `n`, `Ω` an open
cube with `closure H(9) ⊆ Ω`. (Section 8) -/
def FillHypI (p : ConstructionParams d) (n : ℕ) (I : Set (Label d)) (Ω : Set (PDE.Vec d)) : Prop :=
  I.Finite ∧ (∃ H : Set (Label d), IsAdmissibleHierarchy p.S n H ∧ I ⊆ H) ∧
    (∃ (x : PDE.Vec d) (s : ℝ), 0 < s ∧ Ω = cube x s) ∧ closure (fillBalls I 9) ⊆ Ω

/-- The open cube or ball used to cut components in p.fill(ii) (Section 8). -/
def IsFillWindow (U : Set (PDE.Vec d)) : Prop :=
  IsOpen U ∧ ((∃ (x : PDE.Vec d) (s : ℝ), 0 < s ∧ U = cube x s) ∨
    ∃ (x : PDE.Vec d) (s : ℝ), 0 < s ∧ U = eBall x s)

/-- The hypotheses of p.fill(ii): `D̂` is the union of the balls `B_β(3.6)`, `β ∈ I`, where `I`
consists of all labels (of the admissible hierarchy `H` at stage `n`) of a union of components
of `H(3.6)`; `D = D̂` or `D = U ∩ D̂` for an open cube or ball `U`. (Section 8) -/
def FillHypII (p : ConstructionParams d) (n : ℕ) (I : Set (Label d)) (D : Set (PDE.Vec d)) : Prop :=
  ∃ H : Set (Label d), IsAdmissibleHierarchy p.S n H ∧ I ⊆ H ∧ I.Finite ∧
    -- `D̂ := H_I(3.6)` is a union of connected components of `H_H(3.6)`, and `I` is the set of all
    -- labels of `H` whose `3.6`-ball lies in it
    (∀ x ∈ fillBalls I 3.6, connectedComponentIn (fillBalls H 3.6) x ⊆ fillBalls I 3.6) ∧
    (∀ β ∈ H, eBall β.center (3.6 * (cRad d * β.radius)) ⊆ fillBalls I 3.6 → β ∈ I) ∧
    (D = fillBalls I 3.6 ∨ ∃ U : Set (PDE.Vec d), IsFillWindow U ∧ D = U ∩ fillBalls I 3.6)

/-- The labels `I_C` of `I` whose `c`-ball lies in the set `C` (componentwise action). (Section 8) -/
def labelsInside (I : Set (Label d)) (c : ℝ) (C : Set (PDE.Vec d)) : Set (Label d) :=
  {β ∈ I | eBall β.center (c * (cRad d * β.radius)) ⊆ C}

/-- Componentwise action (Section 8): on each connected component `C` of `H_I(c)`, the output
depends only on the labels of `C` and on the input on `C`. -/
def ActsComponentwise {E E' : Type*} (c : ℝ) (I : Set (Label d))
    (Op : Set (Label d) → (PDE.Vec d → E) → PDE.Vec d → E') (dom : (PDE.Vec d → E) → Prop) : Prop :=
  ∀ x ∈ fillBalls I c, ∀ F F' : PDE.Vec d → E, dom F → dom F' →
    F =ᵐ[volume.restrict (connectedComponentIn (fillBalls I c) x)] F' →
      Op I F =ᵐ[volume.restrict (connectedComponentIn (fillBalls I c) x)]
        Op (labelsInside I c (connectedComponentIn (fillBalls I c) x)) F'

/-- The input domain of `Φ`: `w ∈ H¹(Ω)`. (Section 8) -/
def FillDomPhi (Ω : Set (PDE.Vec d)) (w : PDE.Vec d → ℝ) : Prop :=
  ∃ u : PDE.H1Function Ω, u.toFun = w

/-- The input domain of `ℒ`, `ℒ*`: `Y ∈ L^{(4d)'}(Ω; ℝ^d)`. (Section 8) -/
def FillDomL (Ω : Set (PDE.Vec d)) (Y : PDE.Vec d → PDE.Vec d) : Prop :=
  VecMemLp (conjExp (4 * d)) Ω Y

/-- **p.fill(i)** (interior fill) for `Φ, ℒ, ℒ*`, with `C = κ.C` (Section 8). -/
def FillISpec (κ : KitConstants d) (p : ConstructionParams d)
    (Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ)
    (Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d) :
    Prop :=
  κ.Standing p → ∀ (n : ℕ) (I : Set (Label d)) (Ω : Set (PDE.Vec d)), FillHypI p n I Ω →
    -- (a) `∇ Φ w = ℒ ∇ w`; `Φ w - w ∈ H¹₀(Ω)`, vanishing outside `closure H(8)`
    (∀ w : PDE.H1Function Ω,
      MemLp (Φf I Ω w) 2 (volume.restrict Ω) ∧ VecMemLp 2 Ω (Lf I Ω w.grad) ∧
      PDE.HasWeakGradientOn Ω (Φf I Ω w) (Lf I Ω w.grad) ∧
      IsW10pIn 2 Ω (fun x => Φf I Ω w x - w x) (fun x => Lf I Ω w.grad x - w.grad x) ∧
      ∀ x ∈ Ω, x ∉ closure (fillBalls I 8) → Φf I Ω w x = w x) ∧
    -- (b)
    (∀ Y, FillDomL Ω Y → (∀ᵐ x ∂volume, x ∈ Ω \ closure (fillBalls I 8) → Lf I Ω Y x = Y x)) ∧
    (∀ Y, FillDomL Ω Y →
      (∀ᵐ x ∂volume, x ∈ fillBalls I 6 → Lf I Ω Y x = 0 ∧ Lsf I Ω Y x = 0)) ∧
    (∀ Y, FillDomL Ω Y → (∀ᵐ x ∂volume, x ∈ Ω \ fillBalls I 6 → Y x = 0) →
      (∀ᵐ x ∂volume, x ∈ Ω → Lf I Ω Y x = 0 ∧ Lsf I Ω Y x = 0)) ∧
    -- (c)
    (∀ t ∈ ({2, ((4 * d : ℕ) : ℝ≥0∞), conjExp (4 * d)} : Set ℝ≥0∞), ∀ Y, FillDomL Ω Y →
      VecMemLp t Ω Y →
      vecLpNorm t Ω (Lf I Ω Y) + vecLpNorm t Ω (Lsf I Ω Y) ≤
        ENNReal.ofReal (κ.C ^ (n + 1)) * vecLpNorm t Ω Y) ∧
    -- formal adjoint
    (∀ Y Z, FillDomL Ω Y → VecMemLp (4 * d : ℕ) Ω Z →
      ∫ x in Ω, PDE.vecDot (Lf I Ω Y x) (Z x) = ∫ x in Ω, PDE.vecDot (Y x) (Lsf I Ω Z x)) ∧
    (∀ Y Z, VecMemLp 2 Ω Y → VecMemLp 2 Ω Z →
      ∫ x in Ω, PDE.vecDot (Lf I Ω Y x) (Z x) = ∫ x in Ω, PDE.vecDot (Y x) (Lsf I Ω Z x)) ∧
    -- (d)
    (∀ (Y : PDE.Vec d → PDE.Vec d) (q : PDE.Vec d), VecMemLp 2 Ω Y →
      (∀ ψ : PDE.H1Function Ω, ∫ x in Ω, PDE.vecDot (Y x - q) (ψ.grad x) = 0) →
      ∀ ψ : PDE.H1Function Ω, ∫ x in Ω, PDE.vecDot (Lsf I Ω Y x - q) (ψ.grad x) = 0) ∧
    (∀ (Y : PDE.Vec d → PDE.Vec d) (q : PDE.Vec d), VecMemLp 2 Ω Y →
      (∀ ψ : PDE.H10Function Ω, ∫ x in Ω, PDE.vecDot (Y x - q) (ψ.grad x) = 0) →
      ∀ ψ : PDE.H10Function Ω, ∫ x in Ω, PDE.vecDot (Lsf I Ω Y x - q) (ψ.grad x) = 0) ∧
    -- linear, componentwise, covariant, Borel in the labels and the input
    (∀ w w' : PDE.H1Function Ω, ∀ c : ℝ,
      Φf I Ω (fun x => w x + c * w' x) =ᵐ[volume.restrict Ω] fun x => Φf I Ω w x + c * Φf I Ω w' x) ∧
    (∀ Y Y', FillDomL Ω Y → FillDomL Ω Y' → ∀ c : ℝ,
      (Lf I Ω (fun x => Y x + c • Y' x) =ᵐ[volume.restrict Ω] fun x => Lf I Ω Y x + c • Lf I Ω Y' x) ∧
      (Lsf I Ω (fun x => Y x + c • Y' x) =ᵐ[volume.restrict Ω]
        fun x => Lsf I Ω Y x + c • Lsf I Ω Y' x)) ∧
    ActsComponentwise 9 I (fun I' => Φf I' Ω) (FillDomPhi Ω) ∧
    ActsComponentwise 9 I (fun I' => Lf I' Ω) (FillDomL Ω) ∧
    ActsComponentwise 9 I (fun I' => Lsf I' Ω) (FillDomL Ω) ∧
    (∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ,
      (∀ w : PDE.H1Function Ω, Φf (Label.act O z '' I) (actPoint O z '' Ω) (actScalar O z w) =ᵐ[volume.restrict (actPoint O z '' Ω)]
          actScalar O z (Φf I Ω w)) ∧
      (∀ Y, FillDomL Ω Y →
        Lf (Label.act O z '' I) (actPoint O z '' Ω) (actVec O z Y) =ᵐ[volume.restrict (actPoint O z '' Ω)]
          actVec O z (Lf I Ω Y) ∧
        Lsf (Label.act O z '' I) (actPoint O z '' Ω) (actVec O z Y) =ᵐ[volume.restrict (actPoint O z '' Ω)]
          actVec O z (Lsf I Ω Y)))

/-- In cut mode the input must extend by zero to an `H¹` function on the union of the
whole components (Section 8). -/
def FillIIInput (I : Set (Label d)) (D : Set (PDE.Vec d)) (w : PDE.Vec d → ℝ) : Prop :=
  D = fillBalls I 3.6 ∨ ∃ ŵ : PDE.H1Function (fillBalls I 3.6),
    ŵ.toFun =ᵐ[volume.restrict (fillBalls I 3.6)] D.indicator w

/-- **p.fill(ii)** (fill on components) for `Φ_D`, with `C = κ.C` (Section 8). -/
def FillIISpec (κ : KitConstants d) (p : ConstructionParams d)
    (ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ) : Prop :=
  κ.Standing p → ∀ (n : ℕ) (I : Set (Label d)) (D : Set (PDE.Vec d)), FillHypII p n I D →
    (∀ w w' : PDE.H1Function D, ∀ c : ℝ,
      ΦD I D (fun x => w x + c * w' x) =ᵐ[volume.restrict D] fun x => ΦD I D w x + c * ΦD I D w' x) ∧
    (∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ,
      ∀ w : PDE.H1Function D, ΦD (Label.act O z '' I) (actPoint O z '' D) (actScalar O z w) =ᵐ[volume.restrict (actPoint O z '' D)]
        actScalar O z (ΦD I D w)) ∧
    (∀ x ∈ fillBalls I 3.6, let C := connectedComponentIn (fillBalls I 3.6) x
      ∀ w w' : PDE.H1Function D, FillIIInput I D w → FillIIInput I D w' →
        w =ᵐ[volume.restrict (C ∩ D)] w' →
        ΦD I D w =ᵐ[volume.restrict (C ∩ D)] ΦD (labelsInside I 3.6 C) (C ∩ D) w') ∧
    ∀ w : PDE.H1Function D, FillIIInput I D w →
      ∃ DΦ : PDE.Vec d → PDE.Vec d,
        MemLp (ΦD I D w) 2 (volume.restrict D) ∧ VecMemLp 2 D DΦ ∧
        PDE.HasWeakGradientOn D (ΦD I D w) DΦ ∧
        IsW10pIn 2 D (fun x => ΦD I D w x - w x) (fun x => DΦ x - w.grad x) ∧
        (∀ x ∈ D, x ∉ closure (fillBalls I 3.50) → ΦD I D w x = w x) ∧
        -- (a)
        vecLpNorm 2 D DΦ ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
          vecLpNorm 2 (D \ fillBalls I 3.20) w.grad ∧
        -- (b) constant on every `B_β(3.20)` (zero-extended), and depends only on `w` off `H(3.20)`
        (∀ β ∈ I, ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ eBall β.center (3.20 * (cRad d * β.radius)) →
          D.indicator (ΦD I D w) x = c) ∧
        (∀ w' : PDE.H1Function D, w =ᵐ[volume.restrict (D \ fillBalls I 3.20)] w' →
          ΦD I D w =ᵐ[volume.restrict D] ΦD I D w') ∧
        -- (c) whole components
        (D = fillBalls I 3.6 → 0 < volume (D \ fillBalls I 3.20) →
          (∀ m M : ℝ, (∀ᵐ x ∂volume.restrict (D \ fillBalls I 3.20), m ≤ w x ∧ w x ≤ M) →
            ∀ᵐ x ∂volume.restrict D, m ≤ ΦD I D w x ∧ ΦD I D w x ≤ M) ∧
          vecLpNorm ⊤ D DΦ ≤ ENNReal.ofReal κ.C * vecLpNorm ⊤ D w.grad) ∧
        -- (d) components intersected with `U`
        (D ≠ fillBalls I 3.6 →
          eLpNorm (ΦD I D w) ⊤ (volume.restrict D) ≤ eLpNorm w ⊤ (volume.restrict D))


end IsotropicDrift.Construction

end
