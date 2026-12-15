/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
import IsotropicDrift.Foundations.SweepCore.LocalIteration
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Locality of the sweep potentials

The locality requirement in Section 8 holds at a fixed prescribed
active union. Every solve ball lies within the focus domain, so its
local parent region is unchanged by discarding irrelevant labels.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private def focusBall (c : Vec d) (R : ℝ) : SweepDomain → Set (Vec d)
  | .outward => eBall c R
  | .inward r => eBall c r

private theorem mem_relevant_of_subset {Us : Set (Label d)} {c : Vec d} {R : ℝ} {dom : SweepDomain}
    {β : Label d} (hβ : β ∈ Us) (hb : 0 < β.radius)
    (hsub : eBall β.center β.radius ⊆ focusBall c R dom) :
    β ∈ sweepRelevantBalls c R dom Us := by
  have hc : β.center ∈ eBall β.center β.radius := by
    rw [GoodLambda.eBall_eq_roundBall _ hb]
    exact center_mem_euclideanBall _ hb
  exact ⟨hβ, β.center, hc, hsub hc⟩

private theorem eq_higher_inter_of_local {Us Us' : Set (Label d)} {c : Vec d}
    {R : ℝ} {dom : SweepDomain} (h : sweepRelevantBalls c R dom Us = sweepRelevantBalls c R dom Us')
    {U : Set (Vec d)} (hU : U ⊆ focusBall c R dom)
    (j : ℕ) :
    U ∩ higherUnion (nominalList Us) j = U ∩ higherUnion (nominalList Us') j := by
  rw [higherUnion_nominalList, higherUnion_nominalList]
  have aux {S T : Set (Label d)} (he : sweepRelevantBalls c R dom S = sweepRelevantBalls c R dom T)
      :
      U ∩ ballsSet {β ∈ S | j < β.generation} ⊆ U ∩ ballsSet {β ∈ T | j < β.generation} := by
    intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx.2
    obtain ⟨hb, hxb⟩ := mem_iUnion.mp hβ
    have hr : β ∈ sweepRelevantBalls c R dom S := ⟨hb.1, x, hxb, hU hx.1⟩
    exact ⟨hx.1, mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨(he ▸ hr).1, hb.2⟩, hxb⟩⟩⟩
  exact subset_antisymm (aux h) (aux h.symm)

/-- The chosen representative has the given class on its observation domain. -/
theorem sweepInputRepresentative_ae {V : Set (Vec d)} {J : Vec d → Vec d}
    (hJ : AEMeasurable J (volume.restrict V)) :
    J =ᵐ[volume.restrict V] sweepInputRepresentative V J := by
  classical
  rw [sweepInputRepresentative, dite_eq_left hJ]
  exact hJ.ae_eq_mk

/-- At fixed stage, observation ball, domain and active union, the
potentials of Section 8 depend only on the indicated local data.
Equality for (Θ) is stated on the observation ball as in `SweepSpec`. -/
theorem sweepPotentials_local (hd : 0 < d) {Us Us' Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hU' : IsHierarchy (n + 1) Us')
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    {c : Vec d} {R : ℝ} {dom : SweepDomain} {VA : Set (Vec d)} {J J' : Vec d → Vec d}
    (hI : SweepInput Us Vs c R dom VA J)
    (hUs : sweepRelevantBalls c R dom Us = sweepRelevantBalls c R dom Us')
    (hJ : J =ᵐ[volume.restrict (sweepBprime c dom)] J') :
    ((sweepPotentials n Us c R dom VA J).1 =ᵐ[volume] (sweepPotentials n Us' c R dom VA J').1) ∧
      (sweepPotentials n Us c R dom VA J).2 =ᵐ[volume.restrict (eBall c R)]
        (sweepPotentials n Us' c R dom VA J').2 := by
  let V := sweepBprime c dom
  let D := focusBall c R dom
  let W := sweepSet n Us VA
  have hAV : VA ⊆ V := activeUnion_subset_sweepBprime hI.1 hI.2.1
  have hAD : VA ⊆ D := by
    cases dom
    · exact subset_closure.trans (hI.2.2 rfl)
    · exact hAV
  have hWA : W ⊆ VA := by
    intro x hx
    obtain ⟨β, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hβA, hxb⟩ := mem_iUnion.mp hx
    exact sweepBall_subset_activeUnion hd hI.2.1 β (hU.1 β hβ).1 hβA (hContain β hβ) hxb
  have hUeq (β : Label d) (hbA : eBall β.center β.radius ⊆ VA) : β ∈ Us ↔ β ∈ Us' :=
    ⟨fun h => (hUs ▸ mem_relevant_of_subset h (hU.1 β h).1 (hbA.trans hAD)).1,
      fun h => (hUs.symm ▸ mem_relevant_of_subset h (hU'.1 β h).1 (hbA.trans hAD)).1⟩
  have hW : W = sweepSet n Us' VA := by
    have aux {S T : Set (Label d)} (h : ∀ β, eBall β.center β.radius ⊆ VA → β ∈ S → β ∈ T) :
        sweepSet n S VA ⊆ sweepSet n T VA := by
      intro x hx
      obtain ⟨β, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hβA, hxb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨h β hβA hβ, mem_iUnion.mpr ⟨hβA, hxb⟩⟩⟩
    exact subset_antisymm (aux fun β hb => (hUeq β hb).mp) (aux fun β hb => (hUeq β hb).mpr)
  have hS (D₀ : Set (Vec d)) (j : ℕ) :
      sweepStageLabels n j Us VA D₀ = sweepStageLabels n j Us' VA D₀ := by
    ext β
    exact ⟨fun h => ⟨(hUeq β h.2.2.1).mp h.1, h.2⟩, fun h => ⟨(hUeq β h.2.2.1).mpr h.1, h.2⟩⟩
  have hA (D₀ : Set (Vec d)) (j : ℕ) {β : Label d} (hβ : β ∈ sweepStageLabels n j Us VA D₀) :
      sweepBall n β ∩ higherUnion (nominalList Us) j =
        sweepBall n β ∩ higherUnion (nominalList Us') j := by
    apply eq_higher_inter_of_local hUs _ j
    exact (sweepBall_subset_activeUnion hd hI.2.1 β (hU.1 β hβ.1).1 hβ.2.2.1
      (hContain β hβ.1)).trans hAD
  have hJm : AEMeasurable J (volume.restrict V) :=
    aemeasurable_pi_iff.2 fun i => (hI.1.2.1 i).aestronglyMeasurable.aemeasurable
  have he := (sweepInputRepresentative_ae hJm).symm.trans
    (hJ.trans (sweepInputRepresentative_ae (hJm.congr hJ)))
  obtain ⟨hH, hQ⟩ := sweepAssembled_congr hd hU (bounded_activeUnion hI) hW (fun D₀ _ => hS D₀)
    (hWA.trans hAV) (fun D₀ _ j β hβ => hA D₀ j hβ) he
  refine ⟨Filter.EventuallyEq.of_eq hQ, ?_⟩
  have hB : euclideanBall c R ⊆ V := by
    rw [← GoodLambda.eBall_eq_roundBall c hI.1.1]
    cases dom
    · exact subset_univ _
    · exact fun _ hx => lt_trans hx hI.1.2.2.2.1
  have hF := (hJ.filter_mono (ae_mono (Measure.restrict_mono_set _ hB))).sub (ae_restrict_of_ae hH)
  unfold sweepPotentials
  dsimp only
  rw [hQ]
  exact Filter.EventuallyEq.of_eq (sweepObserve_congr_ae c R dom _ hF)

end IsotropicDrift.Foundations.SweepCore
