/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Foundations.RunObligations.InstallSobolev

/-! # Local Sobolev regularity of the output of the update (Section 11) -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem isW1pLocWithGrad_of_continuous {p : ℝ≥0∞}
    {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn univ f Df)
    (hDf : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => Df x i) p (volume.restrict K)) :
    IsW1pLocWithGrad p f Df := by
  refine ⟨?_, hw, fun K hK => hDf K hK.isBounded⟩
  intro U hU hUc _
  let u := installSobolevOn hUc hf.continuousOn
    (hw.restrict hU (subset_univ U)) (hDf U (hUc.isBounded.subset subset_closure))
  exact ⟨u, Filter.Eventually.of_forall (congrFun (installSobolevOn_toFun ..))⟩

/-- The density and matrix entries of a continuous field representative belong to
local Sobolev space with the gradients prescribed in the representative. -/
theorem FieldPair.IsRepresentative.isW1pLocWithGrad {F : FieldPair d}
    (hF : F.IsRepresentative) :
    IsW1pLocWithGrad (2 * d : ℕ) F.rho F.drho ∧
    ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => F.h x i j) (F.dh i j) := by
  obtain ⟨hρ, hh, hDρ, hDh, hmem⟩ := hF
  exact ⟨isW1pLocWithGrad_of_continuous hρ hDρ (fun K hK => (hmem K hK).1),
    fun i j => isW1pLocWithGrad_of_continuous
      ((continuous_apply j).comp ((continuous_apply i).comp hh)) (hDh i j)
      (fun K hK => (hmem K hK).2 i j)⟩

/-- The local Sobolev clauses of `p.update`(a) follow from the representative requirement
in the fixed update relation. -/
theorem UpdateRel.isW1pLocWithGrad {p : ConstructionParams d} {kit : Kit d}
    {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    {upd : FieldPair d} {f : ℕ → Vec d → Vec d}
    (h : UpdateRel p kit n σ Pm st ω upd f) :
    IsW1pLocWithGrad (2 * d : ℕ) upd.rho upd.drho ∧
    ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => upd.h x i j) (upd.dh i j) :=
  h.1.isW1pLocWithGrad

end IsotropicDrift.Construction

end
