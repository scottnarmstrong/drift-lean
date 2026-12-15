/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.RestrictField
public import Mathlib.Probability.IdentDistrib
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.Restriction
import IsotropicDrift.Foundations.CoarseGrainedMore.AffineCovariance
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import PDEFoundation.Measure.AffineVolume

/-!
# Translation of child coefficients to the reference cube

The paper, Section 10.
Condition (a) concerns the laws after translating the children to the same domain.
The coarse-grained matrix factors measurably through the local coefficient datum
and is covariant under translation.
-/

public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U V : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

theorem IsCGData.restrict_domain (h : IsCGData U c) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsCGData V c := by
  obtain ⟨_, hUb, hc, ⟨M, hM⟩, μ, hμ, he⟩ := h
  have hm := Measure.restrict_mono hVU (le_refl (volume : Measure (PDE.Vec d)))
  exact ⟨hV, hUb.subset hVU, hc.mono_measure hm, ⟨M, Filter.Eventually.filter_mono (ae_mono hm) hM⟩,
    μ, hμ, Filter.Eventually.filter_mono (ae_mono hm) he⟩

private theorem translateSet_cube_zero (z : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.translateSet z (cube 0 R) = cube z R := by
  rw [PoincareForms.cube_eq_metric_ball _ hR, PoincareForms.cube_eq_metric_ball _ hR]
  ext x
  rw [PDE.mem_translateSet_iff_sub_mem, Metric.mem_ball, Metric.mem_ball,
    dist_zero_right, dist_eq_norm]

/-- Coarse-graining data on a child cube give valid data on the centered copy. -/
theorem isCGData_centered_child (z : PDE.Vec d) {R : ℝ} (hR : 0 < R)
    (h : IsCGData (cube z R) c) :
    IsCGData (cube 0 R) (fun x => c (z + x)) := by
  obtain ⟨_, _, hc, ⟨M, hM⟩, μ, hμ, he⟩ := h
  have ht := PDE.measurePreserving_addRight_restrict_translateSet z (cube 0 R)
  rw [translateSet_cube_zero z hR] at ht
  have hmp : MeasurePreserving (fun x : PDE.Vec d => x + z)
      (volume.restrict (cube 0 R)) (volume.restrict (cube z R)) := ht
  refine ⟨PoincareForms.isOpen_cube _ _, (PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded,
    ?_, ⟨M, ?_⟩, μ, hμ, ?_⟩
  · simpa only [Function.comp_def, add_comm] using
      hc.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  · simpa only [add_comm] using hmp.quasiMeasurePreserving.ae hM
  · simpa only [add_comm] using hmp.quasiMeasurePreserving.ae he

/-- The coarse-grained matrices on a physical child and on its centered copy agree. -/
theorem coarseGrainedMatrix_eq_centered_child (z : PDE.Vec d) {R : ℝ} (hR : 0 < R)
    (h : IsCGData (cube z R) c) :
    coarseGrainedMatrix (cube z R) c h =
      coarseGrainedMatrix (cube 0 R) (fun x => c (z + x)) (isCGData_centered_child z hR h) := by
  have h₁ := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec h).1
  have h₂ := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
    (coarseGrainedMatrix_spec (isCGData_centered_child z hR h)).1
  have htr := h₂.translate z
  rw [translateSet_cube_zero z hR] at htr
  simpa only [add_comm z, sub_add_cancel] using h₁.unique
    (show IsCoarseGrained (cube z R) c _ from by simpa only [add_comm z, sub_add_cancel] using htr)

/-- The local law of `cᵢ = c(xᵢ + ·)|_{Q₀}` is represented by the existing restriction datum
on `Q₀`, with zero drift coordinates. -/
@[expose] noncomputable def centeredCoefficientDatum (z : PDE.Vec d) (R : ℝ)
    (c : PDE.Vec d → PDE.Mat d) :
    BoundedBorel (cube (0 : PDE.Vec d) R) → PDE.Mat d × (ℕ → PDE.Vec d) :=
  restrictField (cube 0 R) (fun x => c (z + x)) (fun _ _ => 0)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C : Ω → PDE.Vec d → PDE.Mat d}

/-- Identical laws on the centered cube give identical laws of the physical child matrices. -/
theorem identDistrib_coarseGrainedMatrix_of_centered_law {z z' : PDE.Vec d} {R : ℝ}
    (hR : 0 < R) (h : ∀ ω, IsCGData (cube z R) (C ω))
    (h' : ∀ ω, IsCGData (cube z' R) (C ω))
    (hlaw : IdentDistrib (fun ω => centeredCoefficientDatum z R (C ω))
      (fun ω => centeredCoefficientDatum z' R (C ω)) ν ν) :
    IdentDistrib (fun ω => coarseGrainedMatrix (cube z R) (C ω) (h ω))
      (fun ω => coarseGrainedMatrix (cube z' R) (C ω) (h' ω)) ν ν := by
  let V := cube (0 : PDE.Vec d) R
  have hVo : IsOpen V := PoincareForms.isOpen_cube _ _
  have hVb : Bornology.IsBounded V :=
    (PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  let F := coarseGrainedFromLocalRestriction hVo hVb
  have hF (a : PDE.Vec d) (ω : Ω) (ha : IsCGData (cube a R) (C ω)) :
      F (centeredCoefficientDatum a R (C ω)) = coarseGrainedMatrix (cube a R) (C ω) ha := by
    have hb := isCGData_centered_child a hR ha
    obtain ⟨_, _, μ, M, he⟩ := isCGData_iff_exists_ellipticOn.mp hb
    rw [coarseGrainedMatrix_eq_centered_child a hR ha]
    exact (isCoarseGrained_coarseGrainedFromLocalRestriction hVo hVb he _).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec hb).1)
  convert hlaw.comp (measurable_coarseGrainedFromLocalRestriction hVo hVb) using 1
  · funext ω
    exact (hF z ω (h ω)).symm
  · funext ω
    exact (hF z' ω (h' ω)).symm

end IsotropicDrift.Foundations

end
