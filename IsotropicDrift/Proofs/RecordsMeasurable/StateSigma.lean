/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.LocalComp
import IsotropicDrift.Proofs.InductionStep.Sigma
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The state σ-algebra of an open window is coarser than that of the whole space

For an open set `U`, `stateSigma U ≤ stateSigma univ` (Section 6): the local integrals
over bounded Borel subsets of `U` are local integrals over bounded Borel subsets of `ℝ^d`, and the
marks of labels and pending entries whose balls meet the open set `U` form a measurable set of marks.
-/

public section

open MeasureTheory Set MeasurableSpace

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recMeas_isOpen_meets (U : Set (PDE.Vec d)) :
    IsOpen {t : PDE.Vec d × ℝ | ∃ u ∈ U, PDE.vecEuclideanNorm (u - t.1) < t.2} := by
  have : {t : PDE.Vec d × ℝ | ∃ u ∈ U, PDE.vecEuclideanNorm (u - t.1) < t.2} =
      ⋃ u ∈ U, {t : PDE.Vec d × ℝ | PDE.vecEuclideanNorm (u - t.1) < t.2} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [this]
  refine isOpen_biUnion fun u _ => isOpen_lt ?_ continuous_snd
  exact (PDE.continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_fst))

/-- The labels whose ball meets a set form a measurable set of labels. -/
theorem measurableSet_label_meets (U : Set (PDE.Vec d)) :
    MeasurableSet {β : Label d | (eBall β.center β.radius ∩ U).Nonempty} := by
  have h := (recMeas_isOpen_meets U).measurableSet
  refine ⟨(fun t : PDE.Vec d × ℝ × ℕ => (t.1, t.2.1)) ⁻¹'
    {t : PDE.Vec d × ℝ | ∃ u ∈ U, PDE.vecEuclideanNorm (u - t.1) < t.2}, ?_, ?_⟩
  · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) h
  · ext β
    simp only [mem_preimage, mem_ofPred_eq, Label.toTuple, Set.Nonempty, mem_inter_iff]
    constructor
    · rintro ⟨u, hu, hU⟩
      exact ⟨u, hU, hu⟩
    · rintro ⟨u, hU, hu⟩
      exact ⟨u, hu, hU⟩

/-- The pending entries whose base ball meets a set form a measurable set of entries. -/
theorem measurableSet_pending_meets (U : Set (PDE.Vec d)) :
    MeasurableSet {e : PendingEntry d | (eBall e.baseCenter e.baseRadius ∩ U).Nonempty} := by
  have h := (recMeas_isOpen_meets U).measurableSet
  have hS : MeasurableSet[MeasurableSpace.comap PendingEntry.toTuple inferInstance]
      {e : PendingEntry d | (eBall e.baseCenter e.baseRadius ∩ U).Nonempty} := by
    refine ⟨(fun t : Bool × ℕ × PDE.Vec d × ℝ => (t.2.2.1, t.2.2.2)) ⁻¹'
      {t : PDE.Vec d × ℝ | ∃ u ∈ U, PDE.vecEuclideanNorm (u - t.1) < t.2}, ?_, ?_⟩
    · exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)) h
    · ext e
      simp only [mem_preimage, mem_ofPred_eq, PendingEntry.toTuple, Set.Nonempty, mem_inter_iff]
      constructor
      · rintro ⟨u, hu, hU⟩
        exact ⟨u, hU, hu⟩
      · rintro ⟨u, hU, hu⟩
        exact ⟨u, hu, hU⟩
  exact (le_sup_left : MeasurableSpace.comap PendingEntry.toTuple inferInstance ≤
    (inferInstance : MeasurableSpace (PendingEntry d))) _ hS

private theorem recMeas_localIntegrals_univ {U : Set (PDE.Vec d)} :
    Measurable[stateSigma univ] (fun st : State d => localIntegrals U st.fields.values) := by
  have h0 : Measurable[stateSigma univ]
      (fun st : State d => localIntegrals univ st.fields.values) := by
    let _ : MeasurableSpace (State d) := stateSigma univ
    refine Measurable.of_comap_le ?_
    unfold stateSigma fieldPairSigma
    refine le_sup_of_le_left (le_sup_of_le_left (le_of_eq ?_))
    rw [MeasurableSpace.comap_comp]
    rfl
  let _ : MeasurableSpace (State d) := stateSigma univ
  refine measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun o => ?_
  exact measurable_pi_iff.mp (measurable_pi_iff.mp h0 ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩) o

private theorem recMeas_labelCount {B : Set (Label d)} (hB : MeasurableSet B) :
    Measurable[stateSigma univ]
      (fun st : State d => (labelsMeeting univ st.labels ∩ B).encard) := by
  let _ : MeasurableSpace (State d) := stateSigma univ
  refine Measurable.of_comap_le ?_
  refine (MeasurableSpace.comap_mono le_top).trans ?_
  unfold stateSigma
  exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le B hB le_rfl))

private theorem recMeas_pendingCount {B : Set (PendingEntry d)} (hB : MeasurableSet B) :
    Measurable[stateSigma univ]
      (fun st : State d => (pendingMeeting univ st.pending ∩ B).encard) := by
  let _ : MeasurableSpace (State d) := stateSigma univ
  refine Measurable.of_comap_le ?_
  refine (MeasurableSpace.comap_mono le_top).trans ?_
  unfold stateSigma
  exact le_sup_of_le_right (le_iSup₂_of_le B hB le_rfl)

/-- For an open window `U`, the restriction σ-algebra `stateSigma U` is coarser than
`stateSigma univ`. -/
theorem stateSigma_le_univ (U : Set (PDE.Vec d)) : stateSigma U ≤ stateSigma univ := by
  have h : Measurable[stateSigma univ, stateSigma U] (id : State d → State d) := by
    rw [measurable_stateSigma_iff']
    refine ⟨recMeas_localIntegrals_univ, fun A hA => ?_, fun A hA => ?_⟩
    · have heq : (fun st : State d => (labelsMeeting U st.labels ∩ A).encard) =
          fun st => (labelsMeeting univ st.labels ∩ (A ∩ {β | (eBall β.center β.radius ∩ U).Nonempty})).encard := by
        funext st
        congr 1
        ext β
        constructor
        · rintro ⟨⟨hβ, hn⟩, hA⟩
          exact ⟨⟨hβ, hn.mono (inter_subset_inter_right _ (subset_univ _))⟩, hA, hn⟩
        · rintro ⟨⟨hβ, _⟩, hA, hn⟩
          exact ⟨⟨hβ, hn⟩, hA⟩
      show Measurable[stateSigma univ] (fun a : State d => (labelsMeeting U a.labels ∩ A).encard)
      rw [heq]
      exact recMeas_labelCount (hA.inter (measurableSet_label_meets U))
    · have heq : (fun st : State d => (pendingMeeting U st.pending ∩ A).encard) =
          fun st => (pendingMeeting univ st.pending ∩
            (A ∩ {e | (eBall e.baseCenter e.baseRadius ∩ U).Nonempty})).encard := by
        funext st
        congr 1
        ext e
        constructor
        · rintro ⟨⟨he, hn⟩, hA⟩
          exact ⟨⟨he, hn.mono (inter_subset_inter_right _ (subset_univ _))⟩, hA, hn⟩
        · rintro ⟨⟨he, _⟩, hA, hn⟩
          exact ⟨⟨he, hn⟩, hA⟩
      show Measurable[stateSigma univ] (fun a : State d => (pendingMeeting U a.pending ∩ A).encard)
      rw [heq]
      exact recMeas_pendingCount (hA.inter (measurableSet_pending_meets U))
  have := measurable_iff_comap_le.mp h
  rwa [MeasurableSpace.comap_id] at this

end IsotropicDrift.Construction

end
