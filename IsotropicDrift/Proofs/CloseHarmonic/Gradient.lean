/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Proofs.CloseHarmonic.Harmonic
import IsotropicDrift.Proofs.Gradient.Estimate

/-!
# `t.gradient`, closed

Theorem `t.gradient` (Section 8): `gradient_of_harmonic` applied to `p_harmonic`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Theorem `t.gradient`** (Section 8), (i) and (ii); `‖1_S f‖` is the volume-normalized norm of the
restriction (Section 8). `B = B_R(y)`, `u ∈ H¹(2B)` solves `∇·(a ∇u + F) = 0` weakly in `2B`. -/
theorem t_gradient (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R), PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
        (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
          NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
          VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
          VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
              (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F))) := by
  exact gradient_of_harmonic hd (p_harmonic hd)

end IsotropicDrift.Construction

end
