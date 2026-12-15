/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Events
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Basic

/-!
# Definitions for Section 15 and the final rate (Section 15, Section 1)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `ρ̄_n = 𝔼 ∫_{□₀} ρ_n` (Section 15). -/
noncomputable def meanDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Realization d) (run : Run d) (n : ℕ) : ℝ :=
  ∫ ω, (∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) ∂P

/-- `h ∈ 1 + H¹₀(U)` solves `∇·(aᵗ∇h + h b) = 0` weakly in `U` (Section 15). -/
def IsUnitAdjointSolution (U : Set (PDE.Vec d)) (a : PDE.Vec d → PDE.Mat d)
    (b : PDE.Vec d → PDE.Vec d) (u : PDE.H1Function U) : Prop :=
  (∃ v : PDE.H10Function U, (∀ᵐ x ∂volume.restrict U, u.toFun x - 1 = v.toFun x) ∧
      ∀ᵐ x ∂volume.restrict U, u.grad x = v.grad x) ∧
    ∀ φ : PDE.H10Function U,
      IntegrableOn (fun x => PDE.vecDot
          (PDE.matVecMul (a x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x)) U ∧
        ∫ x in U, PDE.vecDot
          (PDE.matVecMul (a x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0

/-- The exponent `γ = min{sτ²/8, τ(1-d/p)/(128d)}` (`e.main.rate`, Section 1). -/
noncomputable def mainRate (d : ℕ) (τ p s : ℝ) : ℝ :=
  min (s * τ ^ 2 / 8) (τ * (1 - d / p) / (128 * d))


end IsotropicDrift.Construction

end
