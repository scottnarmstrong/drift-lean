/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.StructureBounds

/-!
# The structure bounds only see the drift up to almost-everywhere equality

The drift `b ω` of a realization is determined only up to `volume`-null sets (it is an `L^{2d}_loc`
limit).  The bounds `StructureBounds`, `StructureBoundsAt`, `StructureSourceBoundsAt` involve `b`
only inside the volume-normalized norm `avgLpNorm`, hence are invariant under a.e. changes of `b`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.UniverseTransfer

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `avgLpNorm` only depends on its argument almost everywhere. -/
theorem avgLpNorm_congr_ae {p : ENNReal} {U : Set (PDE.Vec d)} {f g : PDE.Vec d → ℝ}
    (h : f =ᵐ[volume] g) : avgLpNorm p U f = avgLpNorm p U g := by
  unfold avgLpNorm
  refine eLpNorm_congr_ae ?_
  have hac : (volume U)⁻¹ • (volume : Measure (PDE.Vec d)).restrict U ≪ volume :=
    (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  exact hac.ae_le h

/-- The gauged drift only depends on `b` almost everywhere. -/
theorem gaugedDrift_congr_ae {a : PDE.Vec d → PDE.Mat d} {b b' : PDE.Vec d → PDE.Vec d}
    {ρ : PDE.Vec d → ℝ} {Dρ : PDE.Vec d → PDE.Vec d} {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d}
    (h : b =ᵐ[volume] b') : gaugedDrift a b ρ Dρ Dh =ᵐ[volume] gaugedDrift a b' ρ Dρ Dh := by
  filter_upwards [h] with x hx
  unfold gaugedDrift
  rw [hx]

/-- `StructureBounds` is invariant under almost-everywhere changes of the drift. -/
theorem structureBounds_congr_drift {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {C : ℝ} {a : PDE.Vec d → PDE.Mat d}
    {b b' : PDE.Vec d → PDE.Vec d} {n : ℕ} {σ : ℝ} {ρ : PDE.Vec d → ℝ}
    {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ}
    {Bstar : Set (PDE.Vec d)} (hb : b =ᵐ[volume] b')
    (hS : StructureBounds S C a b n σ ρ Dρ h Dh H m Bstar) :
    StructureBounds S C a b' n σ ρ Dρ h Dh H m Bstar := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨h1, h2, h3, ?_⟩
  rw [← avgLpNorm_congr_ae (p := ((2 * d : ℕ) : ENNReal)) (U := triadicCube d m) ?_]
  · exact h4
  · filter_upwards [gaugedDrift_congr_ae (a := a) (ρ := ρ) (Dρ := Dρ) (Dh := Dh) hb] with x hx
    simp only [Set.indicator, hx]

/-- `StructureBoundsAt` is invariant under almost-everywhere changes of the drift. -/
theorem structureBoundsAt_congr_drift {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {C : ℝ} {a : PDE.Vec d → PDE.Mat d}
    {b b' : PDE.Vec d → PDE.Vec d} {σ : ℝ} {ρ : PDE.Vec d → ℝ}
    {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ}
    (hb : b =ᵐ[volume] b') (hS : StructureBoundsAt S C a b σ ρ Dρ h Dh H m) :
    StructureBoundsAt S C a b' σ ρ Dρ h Dh H m := by
  obtain ⟨centers, hc, hS⟩ := hS
  exact ⟨centers, hc, structureBounds_congr_drift hb hS⟩

/-- `StructureSourceBoundsAt` is invariant under almost-everywhere changes of the drift. -/
theorem structureSourceBoundsAt_congr_drift {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {C : ℝ} {a : PDE.Vec d → PDE.Mat d}
    {b b' : PDE.Vec d → PDE.Vec d} {σ : ℝ} {ρ : PDE.Vec d → ℝ}
    {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {ρbar : ℝ} {m : ℕ}
    (hb : b =ᵐ[volume] b') (hS : StructureSourceBoundsAt S C a b σ ρ Dρ h Dh H ρbar m) :
    StructureSourceBoundsAt S C a b' σ ρ Dρ h Dh H ρbar m := by
  obtain ⟨h1, h2, h3⟩ := hS
  exact ⟨structureBounds_congr_drift hb h1, h2, h3⟩

end IsotropicDrift.UniverseTransfer

end
