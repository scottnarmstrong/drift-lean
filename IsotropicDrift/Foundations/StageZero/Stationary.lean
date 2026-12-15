/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
import IsotropicDrift.Foundations.CoarseGrainedMore.AffineCovariance
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.CoarseGrainedMeas.Restriction
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import PDEFoundation.Measure.AffineVolume

/-! # Stationarity of the mean coarse-grained matrix -/

public section

open MeasureTheory

namespace IsotropicDrift.StageZero

open Foundations

private theorem translate_elliptic {d : ℕ} {U : Set (PDE.Vec d)} {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (z : PDE.Vec d) (h : EllipticOn (PDE.translateSet z U) a μ M) :
    EllipticOn U (fun x => a (x + z)) μ M := by
  have hp := PDE.measurePreserving_addRight_restrict_translateSet z U
  exact ⟨h.aestronglyMeasurable.comp_measurePreserving hp, h.pos,
    hp.quasiMeasurePreserving.ae h.bound, hp.quasiMeasurePreserving.ae h.elliptic⟩

/-- The common mean used in Section 10 follows from stationarity
(Section 1, A1) and translation covariance of the coarse-grained
matrix. -/
theorem expected_coarseGrained_translate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) (hstat : Stationarity P a bs)
    (U : Set (PDE.Vec d)) (z : Fin d → ℤ)
    (hU : ∀ ω, IsCGData U (a ω))
    (hV : ∀ ω, IsCGData (PDE.translateSet (latticePoint z) U) (a ω)) :
    expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hV ω)) P =
      expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hU ω)) P := by
  cases isEmpty_or_nonempty Ω
  · exact congrArg (fun A => expectedMatrix A P) (funext fun ω => isEmptyElim ω)
  · let v := latticePoint z
    have hDom := isCGData_iff_exists_ellipticOn.mp (hU (Classical.choice ‹Nonempty Ω›))
    obtain ⟨Φ, hmeas, hΦ⟩ := exists_measurable_coarseGrainedFromGlobalRestriction hDom.1 hDom.2.1
    let a' := fun ω x => a ω (x + v)
    let b' := fun m ω x => bs m ω (x + v)
    have hp : Measurable (fun p : Ω × PDE.Vec d => (p.1, p.2 + v)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    have henv' : IsRandomEnvironment a' b' :=
      ⟨henv.1.comp hp, fun m => (henv.2 m).comp hp⟩
    have hEq := expectedMatrix_comp_eq_of_map_eq
      (measurable_restrictField henv Set.univ).aemeasurable
      (measurable_restrictField henv' Set.univ).aemeasurable (hstat z) hmeas
    have hc (ω : Ω) : Φ (restrictField Set.univ (a ω) (fun m => bs m ω)) =
        coarseGrainedMatrix _ _ (hU ω) :=
      (coarseGrainedMatrix_spec (hU ω)).2 _
        ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr
          (hΦ _ _ (isCGData_iff_exists_ellipticOn.mp (hU ω)).2.2))
    have hc' (ω : Ω) : Φ (restrictField Set.univ (a' ω) (fun m => b' m ω)) =
        coarseGrainedMatrix _ _ (hV ω) := by
      obtain ⟨μ, M, hell⟩ := (isCGData_iff_exists_ellipticOn.mp (hV ω)).2.2
      have hc₁ := (hΦ (a' ω) (fun m => b' m ω) ⟨μ, M, translate_elliptic v hell⟩).translate v
      have hc₂ : IsCoarseGrained (PDE.translateSet v U) (a ω)
          (Φ (restrictField Set.univ (a' ω) (fun m => b' m ω))) := by
        simpa only [a', sub_add_cancel] using hc₁
      exact (coarseGrainedMatrix_spec (hV ω)).2 _
        ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr hc₂)
    rwa [funext hc', funext hc] at hEq

end IsotropicDrift.StageZero
