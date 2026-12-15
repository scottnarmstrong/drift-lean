/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Compactness.SigmaCompact
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Coordinate topology for finite families of labelled balls

The scoped topology induces the existing coordinate measurable spaces.
-/

public section

noncomputable section

open Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

@[expose] def labelCoordinates (d : ℕ) : Label d ≃ PDE.Vec d × ℝ × ℕ where
  toFun := Label.toTuple
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

@[expose] def ballCoordinates (d : ℕ) : LBall d ≃ Label d × PDE.Vec d × ℝ where
  toFun B := (B.label, B.center, B.radius)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

scoped instance : MetricSpace (Label d) :=
  MetricSpace.induced (labelCoordinates d) (labelCoordinates d).injective inferInstance

scoped instance : MetricSpace (LBall d) :=
  MetricSpace.induced (ballCoordinates d) (ballCoordinates d).injective inferInstance

private theorem label_isometry : Isometry (labelCoordinates d) :=
  MetricSpace.isometry_induced _ (labelCoordinates d).injective

private theorem ball_isometry : Isometry (ballCoordinates d) :=
  MetricSpace.isometry_induced _ (ballCoordinates d).injective

private theorem measurable_eq_borel_label : (inferInstance : MeasurableSpace (Label d)) = borel (Label d) := by
  change MeasurableSpace.comap (labelCoordinates d) _ =
    @borel (Label d) (TopologicalSpace.induced (labelCoordinates d) _)
  rw [borel_comap]
  exact congrArg (MeasurableSpace.comap (labelCoordinates d)) BorelSpace.measurable_eq

scoped instance : BorelSpace (Label d) := ⟨measurable_eq_borel_label⟩

private theorem measurable_eq_borel_ball : (inferInstance : MeasurableSpace (LBall d)) = borel (LBall d) := by
  change MeasurableSpace.comap (ballCoordinates d) _ =
    @borel (LBall d) (TopologicalSpace.induced (ballCoordinates d) _)
  rw [borel_comap]
  exact congrArg (MeasurableSpace.comap (ballCoordinates d)) BorelSpace.measurable_eq

scoped instance : BorelSpace (LBall d) := ⟨measurable_eq_borel_ball⟩

scoped instance : PolishSpace (Label d) := (labelCoordinates d).polishSpace_induced
scoped instance : PolishSpace (LBall d) := (ballCoordinates d).polishSpace_induced

private theorem sigmaCompact_of_equiv {X Y : Type*} [TopologicalSpace Y] [SigmaCompactSpace Y]
    (f : X ≃ Y) : @SigmaCompactSpace X (TopologicalSpace.induced f inferInstance) := by
  let : TopologicalSpace X := TopologicalSpace.induced f inferInstance
  let e := f.toHomeomorphOfIsInducing ⟨rfl⟩
  apply isSigmaCompact_univ_iff.mp
  have h := isSigmaCompact_univ.image e.symm.continuous
  rwa [image_univ, e.symm.surjective.range_eq] at h

scoped instance : SigmaCompactSpace (Label d) := sigmaCompact_of_equiv (labelCoordinates d)
scoped instance : SigmaCompactSpace (LBall d) := sigmaCompact_of_equiv (ballCoordinates d)

theorem continuous_label_center : Continuous (fun β : Label d => β.center) :=
  (label_isometry (d := d)).continuous.fst

theorem continuous_label_radius : Continuous (fun β : Label d => β.radius) :=
  (label_isometry (d := d)).continuous.snd.fst

theorem continuous_label_generation : Continuous (fun β : Label d => β.generation) :=
  (label_isometry (d := d)).continuous.snd.snd

theorem continuous_ball_label : Continuous (fun B : LBall d => B.label) :=
  (ball_isometry (d := d)).continuous.fst

theorem continuous_ball_center : Continuous (fun B : LBall d => B.center) :=
  (ball_isometry (d := d)).continuous.snd.fst

theorem continuous_ball_radius : Continuous (fun B : LBall d => B.radius) :=
  (ball_isometry (d := d)).continuous.snd.snd

theorem continuous_ball_mk {X : Type*} [TopologicalSpace X]
    {label : X → Label d} {center : X → PDE.Vec d} {radius : X → ℝ}
    (hℓ : Continuous label) (hc : Continuous center) (hr : Continuous radius) :
    Continuous (fun x => (⟨label x, center x, radius x⟩ : LBall d)) :=
  ball_isometry.comp_continuous_iff.mp (hℓ.prodMk (hc.prodMk hr))

end IsotropicDrift.Construction
