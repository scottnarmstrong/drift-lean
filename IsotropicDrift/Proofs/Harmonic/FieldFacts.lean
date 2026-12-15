/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Ambient.Matrix
import PDEFoundation.Sobolev.H1.MeanEnergyOperator
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Small facts about vector fields on a domain

Measurability and restriction of `L²` fields and the action of a matrix field.
-/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem aemeasurable_of_gradMemL2On {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : GradMemL2On U F) : AEMeasurable F (volumeOn U) :=
  aemeasurable_pi_iff.mpr fun i => (hF i).aestronglyMeasurable.aemeasurable

theorem gradMemL2On_mono {U V : Set (Vec d)} {F : Vec d → Vec d} (hVU : V ⊆ U)
    (hF : GradMemL2On U F) : GradMemL2On V F :=
  fun i => (hF i).mono_measure (Measure.restrict_mono hVU le_rfl)

theorem aemeasurable_matVecMul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → Mat d} {v : X → Vec d} (ha : AEMeasurable a μ) (hv : AEMeasurable v μ) :
    AEMeasurable (fun y => matVecMul (a y) (v y)) μ := by
  have hc : Continuous (fun p : Mat d × Vec d => matVecMul p.1 p.2) := by
    unfold matVecMul
    fun_prop
  exact hc.measurable.comp_aemeasurable (ha.prodMk hv)

theorem aestronglyMeasurable_entry {U : Set (Vec d)} {a : Vec d → Mat d}
    (ha : AEStronglyMeasurable a (volume.restrict U)) (i j : Fin d) :
    AEStronglyMeasurable (fun x => a x i j) (volumeOn U) :=
  (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable ha :)

theorem aemeasurable_mat_of_aestronglyMeasurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → Mat d} (ha : AEStronglyMeasurable a μ) : AEMeasurable a μ :=
  aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
    ((show Continuous (fun m : Mat d => m i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable ha).aemeasurable

theorem aem_dot {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    AEMeasurable (fun y => vecDot (F y) (G y)) μ := by
  have hc : Continuous (fun p : Vec d × Vec d => vecDot p.1 p.2) := by
    unfold vecDot
    fun_prop
  exact hc.measurable.comp_aemeasurable (hF.prodMk hG)

theorem aem_norm {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (hF : AEMeasurable F μ) : AEMeasurable (fun y => vecEuclideanNorm (F y)) μ := by
  have hc : Continuous (fun p : Vec d => vecEuclideanNorm p) := by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  exact hc.measurable.comp_aemeasurable hF

theorem matVecMul_sub_one (A : Mat d) (xi : Vec d) :
    matVecMul A xi - xi = matVecMul (A - 1) xi := by
  classical
  change A.mulVec xi - xi = (A - 1).mulVec xi
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

end IsotropicDrift.Construction

end
