/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# The terms of the compact correction formula

Names for the pieces `I`, `Π_D`, `ω_i`, `Y`, `f_j`, `a_j`, `J`, `w` and `𝓔F` of the formulas
Section 11 as they occur inside `IsPatchOut`, together with the unfolding of
`IsPatchOut` in terms of these names.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ}

/-- The other holes meeting `B_{1.4}` (Section 11). -/
def patchI (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d) : Set (Hole d) :=
  {D' ∈ holes p H | D' ≠ D ∧ (D'.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}

/-- The product `Π_D = ∏_{i ∈ I} (1 - ζ_{D_i})` (Section 11). -/
noncomputable def patchPi (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (x : Vec d) : ℝ :=
  ∏ᶠ D' ∈ patchI p H D, (1 - holeCutoff p H D' x)

/-- The generation-ordered weight `ω_i` (Section 11). -/
noncomputable def patchOmega (p : ConstructionParams d) (H : Set (Label d)) (D D' : Hole d)
    (x : Vec d) : ℝ :=
  holeCutoff p H D' x *
    ∏ᶠ (D'' ∈ patchI p H D) (_ : holeGen p H D' < holeGen p H D''),
      (1 - holeCutoff p H D'' x)

/-- The value at the root `x_i` of the product of the higher factors in `ω_i`. -/
noncomputable def patchCoef (p : ConstructionParams d) (H : Set (Label d)) (D D' : Hole d) : ℝ :=
  ∏ᶠ (D'' ∈ patchI p H D) (_ : holeGen p H D' < holeGen p H D''),
    (1 - holeCutoff p H D'' D'.rootCenter)

/-- The current `Y = 𝐜ᵗ∇(d_F + v) + 1_D F + ξ` (Section 11). -/
noncomputable def patchY (c : Vec d → Mat d) (D : Hole d) (F Dv ξ DdF : Vec d → Vec d)
    (x : Vec d) : Vec d :=
  matTVec (c x) (DdF x + Dv x) + vecIndicator D.carrier F x + ξ x

open scoped Classical in
/-- The data `f_0 = ∇χ·Y`, `f_i = -χ(x_i) ∇ω_i·Y` (Section 11). -/
noncomputable def patchf (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d) (Y : Vec d → Vec d) (D' : Hole d)
    (x : Vec d) : ℝ :=
  if D' = D then vecDot (Dχ x) (Y x)
  else -(holeCutoff p H D D'.rootCenter * vecDot (Dω D' x) (Y x))

/-- The annular means `d̄_i` (Section 11). -/
noncomputable def patchMean (p : ConstructionParams d) (H : Set (Label d)) (dF : Vec d → ℝ)
    (D' : Hole d) : ℝ :=
  ⨍ x in clearA D'.rootCenter D'.rootRadius \ obstacleSet (holeBalls p H), dF x

/-- The lifts `a_j = L_{A_j}(-f_j)` (Section 11). -/
noncomputable def patcha (p : ConstructionParams d) (kit : Kit d) (H : Set (Label d))
    (f : Hole d → Vec d → ℝ) (D' : Hole d) : Vec d → Vec d :=
  kit.lift (holeBalls p H) D'.rootCenter D'.rootRadius (holeGen p H D') (fun x => -(f D' x))

/-- The current `J = Π_D χ Y - ∑_{j ∈ I₀} a_j` (Section 11). -/
noncomputable def patchJ (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (Y : Vec d → Vec d) (a : Hole d → Vec d → Vec d) (x : Vec d) : Vec d :=
  (patchPi p H D x * holeCutoff p H D x) • Y x - ∑ᶠ D' ∈ insert D (patchI p H D), a D' x

/-- The scalar of the compact correction (Section 11). -/
noncomputable def patchW (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (v dF : Vec d → ℝ) (x : Vec d) : ℝ :=
  v x + patchPi p H D x * holeCutoff p H D x * dF x +
    ∑ᶠ D' ∈ patchI p H D,
      holeCutoff p H D D'.rootCenter * patchOmega p H D D' x * patchMean p H dF D'

/-- The error `𝓔F` (Section 11). -/
noncomputable def patchE (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (c : Vec d → Mat d) (dF : Vec d → ℝ) (Dχ : Vec d → Vec d)
    (Dω : Hole d → Vec d → Vec d) (a : Hole d → Vec d → Vec d) (x : Vec d) : Vec d :=
  dF x • matTVec (c x) (Dχ x) -
    ∑ᶠ D' ∈ patchI p H D,
      (holeCutoff p H D D'.rootCenter * (dF x - patchMean p H dF D')) • matTVec (c x) (Dω D' x) +
    ∑ᶠ D' ∈ insert D (patchI p H D), a D' x

/-- The prescribed active union: the components of `U'` inside `D` (Section 11). -/
def patchVA (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (tr : ℕ) (D : Hole d) :
    Set (Vec d) :=
  let Us' := dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩
  ⋃ x ∈ {x ∈ ballsSet Us' | connectedComponentIn (ballsSet Us') x ⊆ D.carrier},
    connectedComponentIn (ballsSet Us') x

/-- The sweep potential `Θ[J]` in the outward case on `B_{1.65}` (Section 11). -/
noncomputable def patchTheta (p : ConstructionParams d) (kit : Kit d) (n : ℕ)
    (H : Set (Label d)) (tr : ℕ) (D : Hole d) (J : Vec d → Vec d) : Vec d → Mat d :=
  kit.sweepTheta n (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
    (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) D.rootCenter
    (1.65 * D.rootRadius) SweepDomain.outward (patchVA p n H tr D) J

/-- The witnesses of the compact correction: the Dirichlet solution `d_F` and the bounded weak
gradients of the cutoffs. -/
def PatchWitness (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (c : Vec d → Mat d) (F : Vec d → Vec d) (dF : Vec d → ℝ) (DdF Dχ : Vec d → Vec d)
    (Dω : Hole d → Vec d → Vec d) : Prop :=
  IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
      (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
    VecMemLp ⊤ univ Dχ ∧ HasWeakGradientOn univ (holeCutoff p H D) Dχ ∧
    ∀ D' ∈ patchI p H D, VecMemLp ⊤ univ (Dω D') ∧
      HasWeakGradientOn univ (patchOmega p H D D') (Dω D')

/-- `IsPatchOut` in terms of the named pieces of the formula. -/
theorem isPatchOut_iff (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (H : Set (Label d))
    (tr : ℕ) (D : Hole d) (c : Vec d → Mat d) (F : Vec d → Vec d) (v : Vec d → ℝ)
    (Dv ξ : Vec d → Vec d) (out : PatchOut d) :
    IsPatchOut p kit n H tr D c F v Dv ξ out ↔
      PatchData D c F v Dv ξ ∧
      ∃ (dF : Vec d → ℝ) (DdF Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d),
        PatchWitness p H D c F dF DdF Dχ Dω ∧
        out.w =ᵐ[volume] patchW p H D v dF ∧
        out.P =ᵐ[volume] (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
          (patchTheta p kit n H tr D (patchJ p H D (patchY c D F Dv ξ DdF)
            (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))))) ∧
        out.E =ᵐ[volume] patchE p H D c dF Dχ Dω
          (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) := by
  constructor
  · rintro ⟨hdata, dF, DdF, Dχ, Dω, hsol, hχt, hχ, hω, hw, hP, hE⟩
    exact ⟨hdata, dF, DdF, Dχ, Dω, ⟨hsol, hχt, hχ, hω⟩, hw, hP, hE⟩
  · rintro ⟨hdata, dF, DdF, Dχ, Dω, ⟨hsol, hχt, hχ, hω⟩, hw, hP, hE⟩
    exact ⟨hdata, dF, DdF, Dχ, Dω, hsol, hχt, hχ, hω, hw, hP, hE⟩

end IsotropicDrift.Foundations.PatchA
