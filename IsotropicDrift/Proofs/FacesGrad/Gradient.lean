/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Proofs.Faces.Gradient
import IsotropicDrift.Proofs.Gradient.Estimate

/-! # The face gradient estimate from the harmonic approximation proposition -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.faces`(ii)**, higher integrability (Section 8): under the label count, the potentials
`u, v` of the minimizer of `l.cg`(a) (Section 6) satisfy
`‖1_{Q∖K₂}(∇u, ∇v)‖_{L̲^{4d}(Q)} ≤ C|P|`. -/
theorem faces_gradient_of_harmonic (hd : 3 ≤ d)
    (hHarmonic :
      ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
        IsFixedObstacleBalls p n Bs → ∀ (x : PDE.Vec d) (s kap ωfrac : ℝ) (a : PDE.Vec d → PDE.Mat d),
          0 < s → 0 < kap → kap ≤ 2 * p.K.cEff → 0 ≤ ωfrac → ωfrac ≤ 1 →
          NearIdentityOff p (eBall x (4 * s)) (obstacleSet Bs) a →
          (∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ obstacleSet Bs), OpNormLe (a y - 1) kap) →
          (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x (2 * s)).Nonempty →
            β.radius ≤ etaExt d * s) →
          volume (eBall x (1.6 * s) ∩ ⋃ β ∈ labelsMeeting (eBall x (2 * s)) Bs,
              eBall β.center (1.5 * β.radius)) ≤ ENNReal.ofReal ωfrac * volume (eBall x (1.6 * s)) →
          ∀ h : PDE.H1Function (eBall x (4 * s)),
            (∀ ψ : PDE.H10Function (eBall x (4 * s)),
              ∫ y in eBall x (4 * s), PDE.vecDot (PDE.matVecMul (a y) (h.grad y)) (ψ.grad y) = 0) →
          ∃ (g : PDE.Vec d → ℝ) (Dg : PDE.Vec d → PDE.Vec d),
            let W := eBall x (1.55 * s)
            let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator (obstacleSet Bs)ᶜ h.grad)).toReal
            ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
            (∀ y ∈ W, PDE.euclideanCoordLaplacian g y = 0) ∧
            (∀ y ∈ W, Dg y = fun i => PDE.euclideanCoordDeriv i g y) ∧
            AEStronglyMeasurable Dg (volume.restrict W) ∧ LocallyIntegrableOn Dg W volume ∧
            PDE.HasWeakGradientOn W g Dg ∧
            (∀ y ∈ eBall x (1.51 * s), PDE.vecEuclideanNorm (Dg y) ≤ κ.C * N) ∧
            (∀ y ∈ eBall x s,
              OpNormLe (fun i j => PDE.euclideanCoordSecondDeriv i j g y) (κ.C * s⁻¹ * N)) ∧
            Real.sqrt (⨍ y in eBall x (1.45 * s),
                ((obstacleSet Bs)ᶜ.indicator (fun y => PDE.vecNormSq (h.grad y - Dg y)) y +
                  (obstacleSet Bs).indicator (fun y => PDE.vecDot (h.grad y)
                    (PDE.matVecMul (PDE.symmPart (a y)) (h.grad y))) y)) ≤
              κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N) :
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
  exact faces_gradient_of_gradient_estimate hd (gradient_of_harmonic hd hHarmonic)

end IsotropicDrift.Construction

end
