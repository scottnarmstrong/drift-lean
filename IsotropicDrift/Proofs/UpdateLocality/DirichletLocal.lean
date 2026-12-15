/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateLocality.DirichletCongr
import IsotropicDrift.Proofs.UpdateSolve.Unique

/-!
# Deterministic locality of the zero-data Dirichlet solution

If two coefficient–flux pairs agree a.e. on a bounded open set `U` (for instance the trial ball
`B_{6S}(z)` of substep `ν`, Section 11), then the zero-data Dirichlet solutions agree a.e. on `U`,
values and gradients. This is the deterministic half of the locality of the trials in
Section 11; the Borel dependence on the data is a separate statement.
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Construction

open Foundations RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {A A' : Vec d → Mat d} {F F' : Vec d → Vec d} {μ M : ℝ}

/-- **Locality of the trials.** Solutions of the zero-data Dirichlet problem on `U` for data that
agree a.e. on `U` agree a.e. on `U`, in value and gradient. -/
theorem isDirichletSolution_zero_local (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (hAm : AEStronglyMeasurable A (volume.restrict U)) (hF : MemVectorL2On U F)
    (hAA : ∀ᵐ x ∂volume.restrict U, A x = A' x) (hFF : ∀ᵐ x ∂volume.restrict U, F x = F' x)
    {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (h : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (h' : IsDirichletSolution U A' F' (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du') :
    u =ᵐ[volume.restrict U] u' ∧ Du =ᵐ[volume.restrict U] Du' := by
  have h'' : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du' :=
    (isDirichletSolution_congr hAA hFF (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)).2 h'
  exact isDirichletSolution_zero_unique hd hU hUB hμ hA hAm hF h h''

end IsotropicDrift.Construction

end
