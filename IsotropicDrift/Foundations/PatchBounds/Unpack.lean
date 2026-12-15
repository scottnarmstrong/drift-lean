/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.LiftTerms

/-!
# The clauses of `IsPatchOut` read by the two bounds

A restatement of the relation of Section 11 over the named index set, current and
lift data.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

variable {d : ℕ}

/-- The lift `a_j = L_{A_j}(-f_j)` of Section 11. -/
@[expose] noncomputable def patchLift (p : ConstructionParams d) (kit : Kit d)
    (H : Set (Label d)) (D : Hole d) (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d)
    (Y : Vec d → Vec d) (j : Hole d) : Vec d → Vec d :=
  kit.lift (holeBalls p H) j.rootCenter j.rootRadius (holeGen p H j)
    (fun x => -(patchDatum p H D Dχ Dω Y j x))

/-- The current `J = Π_D χ Y - Σ_{j ∈ I₀} a_j` of Section 11. -/
@[expose] noncomputable def patchJ (p : ConstructionParams d) (kit : Kit d)
    (H : Set (Label d)) (D : Hole d) (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d)
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  fun x => ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x) • Y x -
    ∑ᶠ j ∈ insert D (patchNeighbors p H D), patchLift p kit H D Dχ Dω Y j x

/-- The relation `IsPatchOut` in terms of the objects above. -/
theorem patch_out_unpack {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
    {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F : Vec d → Vec d}
    {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d} {out : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    PatchData D c F v Dv ξ ∧
    ∃ (dF : Vec d → ℝ) (DdF Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
        (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
      VecMemLp ⊤ univ Dχ ∧ HasWeakGradientOn univ (holeCutoff p H D) Dχ ∧
      (∀ i ∈ patchNeighbors p H D, VecMemLp ⊤ univ (Dω i) ∧
        HasWeakGradientOn univ (fun x => holeCutoff p H i x *
          ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
            (1 - holeCutoff p H j x)) (Dω i)) ∧
      out.P =ᵐ[volume] (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
        (kit.sweepTheta n (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
          (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) D.rootCenter
          (1.65 * D.rootRadius) SweepDomain.outward
          (⋃ x ∈ {x ∈ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) |
              connectedComponentIn
                (ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) x ⊆
                D.carrier},
            connectedComponentIn
              (ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) x)
          (patchJ p kit H D Dχ Dω (patchCurrent c D F Dv ξ DdF))) ∧
      out.E =ᵐ[volume] fun x => dF x • matTVec (c x) (Dχ x) -
        ∑ᶠ i ∈ patchNeighbors p H D, (holeCutoff p H D i.rootCenter * (dF x -
            ⨍ z in clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H), dF z)) •
          matTVec (c x) (Dω i x) +
        ∑ᶠ j ∈ insert D (patchNeighbors p H D),
          patchLift p kit H D Dχ Dω (patchCurrent c D F Dv ξ DdF) j x := by
  obtain ⟨hdata, dF, DdF, Dχ, Dω, hsol, hχm, hχw, hω, _, hP, hE⟩ := h
  exact ⟨hdata, dF, DdF, Dχ, Dω, hsol, hχm, hχw, hω, hP, hE⟩

end IsotropicDrift.Foundations.PatchBounds
