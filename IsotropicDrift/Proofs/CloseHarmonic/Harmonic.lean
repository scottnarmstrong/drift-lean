/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.Harmonic.HarmonicApprox

/-!
# `p.harmonic`, closed

Proposition `p.harmonic` (Section 8): `harmonic_of_extension` applied to `p_extension`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.harmonic`** (Section 8). `kap` is the contrast `κ ≤ 2 c_eff` of the statement;
`ωfrac` bounds the fraction of `B_{1.6 s}(x)` covered by the `1.5`-dilates of the nonsubsumed balls
meeting `B_{2s}(x)`; `N = ‖1_{ℝ^d∖K}∇h‖_{L̲²(B_{4s}(x))}`; `g` is smooth and harmonic on `B_{1.55 s}(x)`. The Hessian bound is the one used at Section 10. -/
theorem p_harmonic (hd : 3 ≤ d) :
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
            κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N := by
  exact harmonic_of_extension hd (p_extension hd)

end IsotropicDrift.Construction

end
