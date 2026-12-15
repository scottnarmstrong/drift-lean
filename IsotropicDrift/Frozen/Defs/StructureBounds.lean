/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Frozen.Defs.FaceModified
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.LatticePoint

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- The four bounds of Theorem B(ii) at scale `3^m`, for the stage-`n` data `(σ, ρ, h, ℋ)` and
an exceptional set `B_*` (Section 3). -/
def StructureBounds {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (C : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (n : ℕ) (σ : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (m : ℕ)
    (Bstar : Set (PDE.Vec d)) : Prop :=
  (∀ᵐ x ∂volume, x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ ballUnion 1.60 H → ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (gaugedCoeff a ρ h x - 1) ξ) ≤
        K.cEff * PDE.vecEuclideanNorm ξ) ∧
    (∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ Bstar, ρ x + (ρ x)⁻¹ ≤ (3 : ℝ) ^ (K.delta α * m)) ∧
    (∀ y : Fin d → ℤ, cube (latticePoint y) (S.r n) ⊆ cube 0 (2 * (3 : ℝ) ^ m) \ Bstar →
      ExcessAtMost (cube (latticePoint y) (S.r n))
        (faceModified K H (cube (latticePoint y) (S.r n)) σ (gaugedCoeff a ρ h)) σ
        ((3 : ℝ) ^ (-(K.tau α * m / 2)))) ∧
    ENNReal.ofReal ((3 : ℝ) ^ m) *
        avgLpNorm (2 * d : ℕ) (triadicCube d m)
          ((triadicCube d m \ Bstar).indicator fun x =>
            Real.sqrt (PDE.vecDot (gaugedDrift a b ρ Dρ Dh x)
              (PDE.matVecMul (PDE.symmPart (gaugedCoeff a ρ h x))⁻¹
                (gaugedDrift a b ρ Dρ Dh x)))) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α * m / 5)))

end IsotropicDrift

end
