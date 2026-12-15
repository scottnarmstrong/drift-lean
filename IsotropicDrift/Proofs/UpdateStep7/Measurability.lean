/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Proofs.UpdateStep7.Start

/-!
# `p.update`, Step 7: measurability of the output residual

For a representative pair `F` and measurable `a`, `b`, the drift `aᵗ∇ρ + ρ b - ∇·h` has
a.e. strongly measurable components on every bounded set, hence so has its Euclidean norm.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

/-- The components of `gaugedDrift a b ρ Dρ Dh` are a.e. strongly measurable on a bounded set. -/
theorem gaugedDrift_component_aestronglyMeasurable {a : Vec d → Mat d}
    (ha : AEStronglyMeasurable a (volume : Measure (Vec d)))
    {b : Vec d → Vec d} (hb : AEStronglyMeasurable b (volume : Measure (Vec d)))
    {F : FieldPair d} (hF : F.IsRepresentative) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (j : Fin d) :
    AEStronglyMeasurable (fun x => gaugedDrift a b F.rho F.drho F.dh x j)
      (volume.restrict U) := by
  obtain ⟨hρ, -, -, -, hmem⟩ := hF
  obtain ⟨hDρ, hDh⟩ := hmem U hU
  have h1 : AEStronglyMeasurable (fun x => ∑ i, a x i j * F.drho x i)
      (volume.restrict U) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have hax : AEStronglyMeasurable (fun x => a x i j) (volume.restrict U) := by
      have : Continuous fun A : Mat d => A i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact (this.comp_aestronglyMeasurable ha).mono_measure Measure.restrict_le_self
    exact hax.mul (hDρ i).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun x => F.rho x * b x j) (volume.restrict U) := by
    have hbj : AEStronglyMeasurable (fun x => b x j) (volume.restrict U) :=
      (((continuous_apply j).comp_aestronglyMeasurable hb)).mono_measure Measure.restrict_le_self
    exact hρ.aestronglyMeasurable.mul hbj
  have h3 : AEStronglyMeasurable (fun x => ∑ i, F.dh i j x i) (volume.restrict U) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hDh i j i).aestronglyMeasurable
  refine ((h1.add h2).sub h3).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [gaugedDrift, PDE.matVecMul]

/-- The Euclidean norm of the drift is a.e. strongly measurable on a bounded set. -/
theorem gaugedDrift_norm_aestronglyMeasurable {a : Vec d → Mat d}
    (ha : AEStronglyMeasurable a (volume : Measure (Vec d)))
    {b : Vec d → Vec d} (hb : AEStronglyMeasurable b (volume : Measure (Vec d)))
    {F : FieldPair d} (hF : F.IsRepresentative) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (gaugedDrift a b F.rho F.drho F.dh x))
      (volume.restrict U) := by
  have h : AEStronglyMeasurable (fun x => gaugedDrift a b F.rho F.drho F.dh x)
      (volume.restrict U) :=
    (aemeasurable_pi_iff.mpr fun j =>
      (gaugedDrift_component_aestronglyMeasurable ha hb hF hU j).aemeasurable).aestronglyMeasurable
  exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable h

end IsotropicDrift.Construction.UpdateStep7

end
