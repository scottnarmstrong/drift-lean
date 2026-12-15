/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Cutoffs
import IsotropicDrift.Foundations.PatchCore.CutoffGradient

/-!
# Existence of the compact correction

The formula `e.patch` (Section 11) can be evaluated: `d_F` exists by Lax–Milgram and the
cutoffs have bounded weak gradients.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ : Vec d → Vec d}
  {v : Vec d → ℝ}

/-- Every Dirichlet solution `d_F` can be completed to a witness of the formula. -/
theorem PatchGeom.exists_witness (G : PatchGeom κ p n H tr D) {dF : Vec d → ℝ}
    {DdF : Vec d → Vec d}
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (c x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF) :
    ∃ (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d),
      PatchWitness p H D c F dF DdF Dχ Dω := by
  have hχ := holeCutoff_hasWeakGradientOn (p := p) (H := H) (G.radius_pos D G.mem)
  exact ⟨classicalGradient (holeCutoff p H D),
    fun D' x => patchCoef p H D D' • classicalGradient (holeCutoff p H D') x,
    hsol, hχ.2.1, hχ.1, fun _ hi => G.omega_weakGradient hi⟩

/-- A compact correction of every admissible datum exists. -/
theorem PatchCtx.exists_patchOut (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) :
    ∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out := by
  obtain ⟨dF, DdF, hsol⟩ := X.solve F hdata.1
  obtain ⟨Dχ, Dω, W⟩ := X.geom.exists_witness hsol
  let a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))
  exact ⟨⟨patchW p H D v dF,
      (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
        (patchTheta p kit n H tr D (patchJ p H D (patchY c D F Dv ξ DdF) a)),
      patchE p H D c dF Dχ Dω a⟩,
    (isPatchOut_iff p kit n H tr D c F v Dv ξ _).mpr
      ⟨hdata, dF, DdF, Dχ, Dω, W, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl⟩⟩

end IsotropicDrift.Foundations.PatchA
