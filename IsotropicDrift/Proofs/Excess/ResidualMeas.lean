/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import PDEFoundation.Ambient.EuclideanNorm

/-! # Measurability of the residuals and drift increments -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem aemeasurable_of_local {f : Vec d → ℝ}
    (h : ∀ k : ℕ, AEMeasurable f (volume.restrict (Metric.closedBall (0 : Vec d) k))) :
    AEMeasurable f volume := by
  have hu : (⋃ k : ℕ, Metric.closedBall (0 : Vec d) k) = univ :=
    Metric.iUnion_closedBall_nat 0
  have h' := AEMeasurable.iUnion h
  rwa [hu, Measure.restrict_univ] at h'

private theorem aemeasurable_drift {Lam : ℝ} {ω : Realization d}
    (hω : InRealizationSpace Lam ω) (m : ℕ) (i : Fin d) :
    AEMeasurable (fun x => ω.b m x i) volume :=
  aemeasurable_of_local fun k =>
    (hω.2.2 m _ (isCompact_closedBall (0 : Vec d) k) i).aemeasurable

private theorem aemeasurable_vecNorm {f : Vec d → Vec d}
    (h : ∀ i, AEMeasurable (fun x => f x i) volume) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (f x)) volume := by
  have hf : AEMeasurable f volume := aemeasurable_pi_iff.mpr h
  exact (continuous_vecEuclideanNorm.measurable.comp_aemeasurable hf).aestronglyMeasurable

/-- The drift increments are measurable. -/
theorem aestronglyMeasurable_increment {Lam : ℝ} {ω : Realization d}
    (hω : InRealizationSpace Lam ω) (m m' : ℕ) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (ω.b m x - ω.b m' x)) volume :=
  aemeasurable_vecNorm fun i => by
    simp only [Pi.sub_apply]
    exact (aemeasurable_drift hω m i).sub (aemeasurable_drift hω m' i)

/-- The residual of a state with representative fields is measurable. -/
theorem aestronglyMeasurable_residual {Lam : ℝ} {ω : Realization d}
    (hω : InRealizationSpace Lam ω) {st : State d} (hrep : st.fields.IsRepresentative)
    (m : ℕ) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (st.residual ω m x)) volume := by
  refine aemeasurable_vecNorm fun j => ?_
  have hρ : AEMeasurable st.fields.rho volume := hrep.1.aemeasurable
  have hDρ (i : Fin d) : AEMeasurable (fun x => st.fields.drho x i) volume :=
    aemeasurable_of_local fun k =>
      ((hrep.2.2.2.2 _ Metric.isBounded_closedBall).1 i).aemeasurable
  have hDh (i j l : Fin d) : AEMeasurable (fun x => st.fields.dh i j x l) volume :=
    aemeasurable_of_local fun k =>
      ((hrep.2.2.2.2 _ Metric.isBounded_closedBall).2 i j l).aemeasurable
  have ha (i k : Fin d) : AEMeasurable (fun x => ω.a x i k) volume := by
    have hc : Continuous (fun A : Mat d => A i k) :=
      (continuous_apply k).comp (continuous_apply i)
    exact (hc.comp_aestronglyMeasurable hω.1).aemeasurable
  change AEMeasurable (fun x => matVecMul (ω.a x).transpose (st.fields.drho x) j +
    st.fields.rho x * ω.b m x j - ∑ i, st.fields.dh i j x i) volume
  refine ((AEMeasurable.add ?_ (hρ.mul (aemeasurable_drift hω m j)))).sub
    (Finset.aemeasurable_fun_sum _ fun i _ => hDh i j i)
  simp only [matVecMul, Matrix.transpose_apply]
  exact Finset.aemeasurable_fun_sum _ fun i _ => (ha i j).mul (hDρ i)

end IsotropicDrift.Construction

end
