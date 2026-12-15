/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.AssembleCurrent
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Locality throughout the generation sweep

At Section 8 the output uses only the relevant ball data and the
incoming field on the observation domain. This module propagates the
single-ball locality through the finite generation order.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private theorem finiteSum_congr_ae {S : Set (Label d)} (hS : S.Finite)
    {F G : S → Vec d → Vec d} (h : ∀ i, F i =ᵐ[volume] G i) :
    (fun x => ∑ᶠ i, F i x) =ᵐ[volume] fun x => ∑ᶠ i, G i x := by
  let : Fintype S := hS.fintype
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [finsum_eq_sum_of_fintype, hx]

private theorem sweepStage_congr {Us Us' : Set (Label d)} {VA W V : Set (Vec d)}
    {j : ℕ} (hS : sweepStageLabels n j Us VA W = sweepStageLabels n j Us' VA W)
    (hFin : (sweepStageLabels n j Us VA W).Finite)
    (hb : ∀ β ∈ sweepStageLabels n j Us VA W, 0 < β.radius)
    (hd : 0 < d)
    (hV : ∀ β ∈ sweepStageLabels n j Us VA W, sweepBall n β ⊆ V)
    (hA : ∀ β ∈ sweepStageLabels n j Us VA W,
      sweepBall n β ∩ higherUnion (nominalList Us) j =
        sweepBall n β ∩ higherUnion (nominalList Us') j)
    {F G : Vec d → Vec d} (hF : F =ᵐ[volumeOn V] G) :
    (sweepStageCurrent n j Us VA W F =ᵐ[volume] sweepStageCurrent n j Us' VA W G) ∧
      sweepStagePotential n j Us VA W F = sweepStagePotential n j Us' VA W G := by
  let S := sweepStageLabels n j Us VA W
  let A := higherUnion (nominalList Us) j
  let A' := higherUnion (nominalList Us') j
  have h (β : S) :
      (sweepLabelCurrent n β.1 A F =ᵐ[volume] sweepLabelCurrent n β.1 A' G) ∧
        sweepLabelPotential n β.1 A F = sweepLabelPotential n β.1 A' G := by
    obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd β.1 (hb β.1 β.2)
    have hR : β.1.radius < sweepRadius n β.1 :=
      sub_pos.mp ((div_pos (mul_pos hμ (hb β.1 β.2)) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
    have he := (sweepBall_eq_eBall_sweepRadius n β.1).trans
      (GoodLambda.eBall_eq_roundBall _ ((hb β.1 β.2).trans hR))
    apply sweepLabel_congr β.1 (hb β.1 β.2) hR
    · simpa only [he] using hA β.1 β.2
    · rw [← he]
      exact hF.filter_mono (ae_mono (Measure.restrict_mono_set _ (hV β.1 β.2)))
  constructor
  · unfold sweepStageCurrent
    rw [← hS]
    exact finiteSum_congr_ae hFin (fun β => (h β).1)
  · unfold sweepStagePotential
    rw [← hS]
    funext x
    congr 1
    funext β
    exact congrFun (h β).2 x

/-- Componentwise accumulation agrees when the selected balls and
their parent regions in the solve balls agree. -/
theorem sweepIterate_congr {Us Us' : Set (Label d)} {VA W V : Set (Vec d)}
    (hd : 0 < d) (hU : IsHierarchy (n + 1) Us) (hVA : Bornology.IsBounded VA)
    (hS : ∀ j, sweepStageLabels n j Us VA W = sweepStageLabels n j Us' VA W)
    (hV : ∀ j, ∀ β ∈ sweepStageLabels n j Us VA W, sweepBall n β ⊆ V)
    (hA : ∀ j, ∀ β ∈ sweepStageLabels n j Us VA W,
      sweepBall n β ∩ higherUnion (nominalList Us) j =
        sweepBall n β ∩ higherUnion (nominalList Us') j)
    {J J' : Vec d → Vec d} (hJ : J =ᵐ[volumeOn V] J') (k : ℕ) :
    ((sweepIterate n Us VA W J k).1 =ᵐ[volume] (sweepIterate n Us' VA W J' k).1) ∧
      (sweepIterate n Us VA W J k).2 = (sweepIterate n Us' VA W J' k).2 := by
  induction k with
  | zero => exact ⟨Filter.EventuallyEq.rfl, rfl⟩
  | succ k ih =>
    let j := 8 + (k + 1)
    let L := sweepIterate n Us VA W J k
    let L' := sweepIterate n Us' VA W J' k
    let F := fun x => J x - L.1 x
    let G := fun x => J' x - L'.1 x
    have hF : F =ᵐ[volumeOn V] G := hJ.sub (ae_restrict_of_ae ih.1)
    have hFin : (sweepStageLabels n j Us VA W).Finite :=
      (finite_sweep_labels hU hVA).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
    have h := sweepStage_congr (hS j) hFin (fun β hβ => (hU.1 β hβ.1).1) hd (hV j) (hA j) hF
    exact ⟨ih.1.add h.1, congrArg₂ (fun f g : Vec d → Mat d => f + g) ih.2 h.2⟩

/-- Agreement of the local inputs entails agreement of the assembled
current classes and equality of the assembled skew potential. -/
theorem sweepAssembled_congr {Us Us' : Set (Label d)} {VA V : Set (Vec d)}
    (hd : 0 < d) (hU : IsHierarchy (n + 1) Us) (hVA : Bornology.IsBounded VA)
    (hW : sweepSet n Us VA = sweepSet n Us' VA)
    (hS : ∀ D ∈ components (sweepSet n Us VA), ∀ j,
      sweepStageLabels n j Us VA D = sweepStageLabels n j Us' VA D)
    (hV : sweepSet n Us VA ⊆ V)
    (hA : ∀ D ∈ components (sweepSet n Us VA), ∀ j, ∀ β ∈ sweepStageLabels n j Us VA D,
      sweepBall n β ∩ higherUnion (nominalList Us) j =
        sweepBall n β ∩ higherUnion (nominalList Us') j)
    {J J' : Vec d → Vec d} (hJ : J =ᵐ[volumeOn V] J') :
    ((sweepAssembled n Us VA J).1 =ᵐ[volume] (sweepAssembled n Us' VA J').1) ∧
      (sweepAssembled n Us VA J).2 = (sweepAssembled n Us' VA J').2 := by
  let W := sweepSet n Us VA
  let I := ↥(components W)
  have hc : ∀ D : I, D.1 ⊆ W := by
    rintro ⟨D, x, _, rfl⟩
    exact connectedComponentIn_subset _ _
  let : Countable I := (sweep_components_cover (isOpen_sweepSet Us VA)).1
  have h (D : I) := sweepIterate_congr hd hU hVA (hS D.1 D.2)
    (fun j β hβ => hβ.2.2.2.trans ((hc D).trans hV)) (hA D.1 D.2) hJ (n - 7)
  unfold sweepAssembled
  dsimp only
  rw [← hW]
  constructor
  · filter_upwards [ae_all_iff.mpr (fun D : I => (h D).1)] with x hx
    congr 1
    funext D
    exact hx D
  · funext x
    congr 1
    funext D
    exact congrFun (h D).2 x

end IsotropicDrift.Foundations.SweepCore
