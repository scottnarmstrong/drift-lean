/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsSolZero
import IsotropicDrift.Proofs.CloseHarmonic.Harmonic
import IsotropicDrift.Proofs.FacesGrad.Gradient

/-!
# `p.faces (ii)`, closed

`faces_gradient_of_harmonic` applied to `p_harmonic`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.faces`(ii)**, higher integrability (Section 8): under the label count, the potentials
`u, v` of the minimizer of `l.cg`(a) (Section 6) satisfy
`‖1_{Q∖K₂}(∇u, ∇v)‖_{L̲^{4d}(Q)} ≤ C|P|`. -/
theorem faces_gradient (hd : 3 ≤ d) :
    ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
      ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
      ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
      ∀ u v : PDE.H1Function Q,
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
      (∀ᵐ x ∂volume.restrict Q, q + g x =
        PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
      VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
      VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
      avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
          Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)) := by
  exact faces_gradient_of_harmonic hd (p_harmonic hd)

end IsotropicDrift.Construction

end
