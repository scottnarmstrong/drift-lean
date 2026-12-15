/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Proofs.ClosingFinal.TheoremAExplicit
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
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau

/-!
# Provider of `IsotropicDrift.quantitative_dirichlet_homogenization_explicit`

The statement, proved by `thmAexplicit_of_update_acd` applied to `update_a`, `update_c`,
`update_d`.
-/

public section

open MeasureTheory

universe u

namespace IsotropicDrift.Provider

open IsotropicDrift IsotropicDrift.Construction

/-- **The two remarks after Theorem A** (Section 1, `e.main.rate`). Theorem A holds
with the explicit exponent `γ = min{s τ²/8, τ (1 - d/p) / (128 d)}`, with `s = 1` in (i), where
`τ(d,α)` is the exponent of `e.ind.exponents`; and the estimate of (ii) holds, with `s = 1`, for
`f ∈ H¹(□_m)`, with `‖∇f‖_{L̲²(□_m)}` in place of `[f]_{C^{0,1}(□_m)}` (solvability: Section 6, Lemma `l.rough`(i)).
`τ` depends on `K` through `K.gammaA` only, and `K` depends on `d` only. This `K` is not tied to the
constants of Theorem B. -/
theorem quantitative_dirichlet_homogenization_explicit (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ C : ℝ → ℝ → ℝ,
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
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        (∀ f : PDE.Vec d → ℝ,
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
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
            (X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p s * (3 : ℝ) ^
                    (-(min (s * K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                      holderSeminorm (triadicCube d m) s f))) ∧
        ∀ f : PDE.H1Function (triadicCube d m),
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun uhom →
            X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f.toFun +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * m)) *
                      avgLpNorm 2 (triadicCube d m)
                        (fun x => PDE.vecEuclideanNorm (f.grad x))) :=
  ClosingFinal.thmAexplicit_of_update_acd d hd (h_update_a := update_a hd) (h_update_c := update_c hd) (h_update_d := update_d hd)

end IsotropicDrift.Provider
