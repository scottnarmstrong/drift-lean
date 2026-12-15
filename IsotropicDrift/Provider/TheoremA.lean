/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Proofs.ClosingFinal.TheoremA
import IsotropicDrift.Proofs.UpdateAMeas.Main
import IsotropicDrift.Proofs.UpdateCClose.Final
import IsotropicDrift.Proofs.Final.Update
public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HolderSeminorm

/-!
# Provider of `IsotropicDrift.quantitative_dirichlet_homogenization`

The statement (Section 1), proved by `thmA_of_update_acd` applied to the exact
`update_a`, `update_c`, `update_d`.
-/

public section

open MeasureTheory

universe u

namespace IsotropicDrift.Provider

open IsotropicDrift IsotropicDrift.Construction

/-- **Theorem A** (`t.main`, Section 1). -/
theorem quantitative_dirichlet_homogenization (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1 < α)
    (hαd : α ≤ d / 2) :
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ γ C : ℝ → ℝ → ℝ,
      (∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 → 0 < γ p s) ∧
    ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
      ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ (g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)) (f : PDE.Vec d → ℝ),
        holderSeminorm (closure (triadicCube d m)) s f < ⊤ →
        UniquelySolvable (fun u => HasBoundaryValues u g ∧
          IsWeakSolution (triadicCube d m) (a ω) (b ω) f u) ∧
        UniquelySolvable (fun u => HasBoundaryValues u g ∧
          IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f u) ∧
        ∀ u uhom : PDE.H1Function (triadicCube d m),
          HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f u →
          HasBoundaryValues uhom g →
          IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f uhom →
          (Xbd ω ≤ 3 ^ m → (∀ x ∈ closure (triadicCube d m), f x = 0) →
            ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                  (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
          (X ω ≤ 3 ^ m →
            ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                    holderSeminorm (triadicCube d m) s f)) :=
  ClosingFinal.thmA_of_update_acd d hd α hα hαd (h_update_a := update_a hd) (h_update_c := update_c hd) (h_update_d := update_d hd)

end IsotropicDrift.Provider
