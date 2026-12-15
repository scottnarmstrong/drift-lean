/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentSweep
import IsotropicDrift.Foundations.SweepCore.IterationData
import IsotropicDrift.Foundations.SweepCore.OneBallLinearity
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Linearity along the sweep generations

The response for a prescribed active family in Section 8 is linear
by iteration of the one-ball current and potential identities.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private theorem sweepStage_add_smul (hd : 2 ≤ d) {Us : Set (Label d)} {j : ℕ}
    {VA W V : Set (Vec d)} (hU : IsHierarchy (n + 1) Us) (hBound : Bornology.IsBounded VA)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hV : MeasurableSet V) (hWV : W ⊆ V)
    {F G L : Vec d → Vec d} (hFm : Measurable F) (hGm : Measurable G)
    (hF : VecMemLp (2 * d : ℕ) V F) (hG : VecMemLp (2 * d : ℕ) V G)
    (hFs : IsDivFreeOn V F) (hGs : IsDivFreeOn V G) (a : ℝ)
    (he : L =ᵐ[volumeOn V] (F + a • G)) :
    (sweepStageCurrent n j Us VA W L =ᵐ[volume] fun x =>
      sweepStageCurrent n j Us VA W F x + a • sweepStageCurrent n j Us VA W G x) ∧
    sweepStagePotential n j Us VA W L = fun x =>
      sweepStagePotential n j Us VA W F x + a • sweepStagePotential n j Us VA W G x := by
  let S := sweepStageLabels n j Us VA W
  let A := higherUnion (nominalList Us) j
  have hFin : S.Finite := (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
  let : Fintype S := hFin.fintype
  have hs (β : S) :
      (sweepLabelCurrent n β.1 A L =ᵐ[volume] fun x =>
        sweepLabelCurrent n β.1 A F x + a • sweepLabelCurrent n β.1 A G x) ∧
      sweepLabelPotential n β.1 A L = fun x =>
        sweepLabelPotential n β.1 A F x + a • sweepLabelPotential n β.1 A G x := by
    let B : LBall d := ⟨β.1, β.1.center, β.1.radius⟩
    have hB : B ∈ nominalList Us := ⟨β.1, β.2.1, rfl⟩
    have hβ : B.toLabel = β.1 := by
      unfold B LBall.toLabel
      cases β.1
      rfl
    have hb : 0 < B.radius := (hU.1 β.1 β.2.1).1
    have hBV : sweepBall n B.toLabel ⊆ V := hβ.symm ▸ β.2.2.2.2.trans hWV
    have hf := fun i => (hF i).mono_measure (Measure.restrict_mono_set _ hBV)
    have hg := fun i => (hG i).mono_measure (Measure.restrict_mono_set _ hBV)
    have hh := sweepLabel_add_smul (n := n) hd hGeom hB hb hFm hGm hf hg
      (isDivFreeOn_of_subset hBV hV hFs) (isDivFreeOn_of_subset hBV hV hGs) a
    have hj : B.label.generation = j := β.2.2.1
    dsimp only at hh
    rw [hβ, hj] at hh
    have hd₀ : 0 < d := by omega
    obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd₀ β.1 hb
    have hR : β.1.radius < sweepRadius n β.1 :=
      sub_pos.mp ((div_pos (mul_pos hμ hb) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
    have hround := (sweepBall_eq_eBall_sweepRadius n β.1).trans
      (GoodLambda.eBall_eq_roundBall _ (hb.trans hR))
    have hLV : L =ᵐ[volumeOn (euclideanBall β.1.center (sweepRadius n β.1))] (F + a • G) := by
      rw [← hround]
      exact he.filter_mono (ae_mono (Measure.restrict_mono_set _ (β.2.2.2.2.trans hWV)))
    have h := sweepLabel_congr β.1 hb hR (A := A) (A' := A) rfl hLV
    exact ⟨h.1.trans hh.1, h.2.trans hh.2⟩
  constructor
  · filter_upwards [ae_all_iff.mpr (fun β : S => (hs β).1)] with x hx
    change (∑ᶠ β : S, sweepLabelCurrent n β.1 A L x) =
      (∑ᶠ β : S, sweepLabelCurrent n β.1 A F x) + a • (∑ᶠ β : S, sweepLabelCurrent n β.1 A G x)
    simp only [finsum_eq_sum_of_fintype, hx, Finset.sum_add_distrib, Finset.smul_sum]
  · funext x
    change (∑ᶠ β : S, sweepLabelPotential n β.1 A L x) =
      (∑ᶠ β : S, sweepLabelPotential n β.1 A F x) + a • (∑ᶠ β : S, sweepLabelPotential n β.1 A G x)
    have hh (β : S) := congrFun (hs β).2 x
    simp only [finsum_eq_sum_of_fintype, hh, Finset.sum_add_distrib, Finset.smul_sum]

/-- The current and potential obtained by the finite iteration are
linear on measurable solenoidal data, up to a.e. equality of currents. -/
theorem sweepIterate_add_smul (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {J₀ : Vec d → Vec d} {VA : Set (Vec d)}
    (hAct : IsActiveUnion Us Vs c R J₀ VA) (hBound : Bornology.IsBounded VA)
    (x : Vec d) {V : Set (Vec d)} (hV : MeasurableSet V) (hAV : VA ⊆ V)
    {J J' : Vec d → Vec d} (hJm : Measurable J) (hJ'm : Measurable J')
    (hJ : VecMemLp (2 * d : ℕ) V J) (hJ' : VecMemLp (2 * d : ℕ) V J')
    (hs : IsDivFreeOn V J) (hs' : IsDivFreeOn V J') (a : ℝ) (k : ℕ) :
    let W := connectedComponentIn (sweepSet n Us VA) x
    let L := sweepIterate n Us VA W (J + a • J') k
    let A := sweepIterate n Us VA W J k
    let B := sweepIterate n Us VA W J' k
    (L.1 =ᵐ[volume] A.1 + a • B.1) ∧ L.2 = A.2 + a • B.2 := by
  intro W L A B
  have hd₀ : 0 < d := by omega
  have hWV : W ⊆ V := (sweepComponent_subset_activeComponent hd₀ hAct
    (fun β hβ => (hU.1 β hβ).1) hContain x).trans ((connectedComponentIn_subset VA x).trans hAV)
  dsimp only [L, A, B]
  clear L A B
  induction k with
  | zero =>
    change ((0 : Vec d → Vec d) =ᵐ[volume] 0 + a • 0) ∧ (0 : Vec d → Mat d) = 0 + a • 0
    simp only [smul_zero, add_zero, Filter.EventuallyEq.rfl, and_self]
  | succ k ih =>
    let j := 8 + (k + 1)
    let L := sweepIterate n Us VA W (J + a • J') k
    let A := sweepIterate n Us VA W J k
    let B := sweepIterate n Us VA W J' k
    let F := fun y => J y - A.1 y
    let G := fun y => J' y - B.1 y
    let E := fun y => (J + a • J') y - L.1 y
    have he : E =ᵐ[volumeOn V] F + a • G := by
      filter_upwards [ae_restrict_of_ae ih.1] with y hy
      change J y + a • J' y - L.1 y = J y - A.1 y + a • (J' y - B.1 y)
      have hh : L.1 y = A.1 y + a • B.1 y := hy
      rw [hh, smul_sub]
      abel
    have hF := sweepIterate_residual_spec hd hU hUV hGeom hContain hSep hAct hBound x hV hAV hJm hJ
        hs k
    have hG := sweepIterate_residual_spec hd hU hUV hGeom hContain hSep hAct hBound x hV hAV hJ'm
        hJ' hs' k
    have hf := hJm.sub (measurable_sweepIterate_current hd₀ hU hBound (W := W) hJm k)
    have hg := hJ'm.sub (measurable_sweepIterate_current hd₀ hU hBound (W := W) hJ'm k)
    have hh := sweepStage_add_smul (n := n) (j := j) hd hU hBound hGeom hV hWV
      hf hg hF.1 hG.1 hF.2 hG.2 a he
    constructor
    · filter_upwards [ih.1, hh.1] with y hy hz
      change L.1 y + sweepStageCurrent n j Us VA W E y =
        (A.1 y + sweepStageCurrent n j Us VA W F y) + a • (B.1 y + sweepStageCurrent n j Us VA W G
            y)
      have hLy : L.1 y = A.1 y + a • B.1 y := hy
      rw [hLy, hz, smul_add]
      abel
    · funext y
      change L.2 y + sweepStagePotential n j Us VA W E y =
        (A.2 y + sweepStagePotential n j Us VA W F y) + a • (B.2 y + sweepStagePotential n j Us VA W
            G y)
      have hLy : L.2 y = A.2 y + a • B.2 y := congrFun ih.2 y
      rw [hLy, congrFun hh.2 y, smul_add]
      abel

end IsotropicDrift.Foundations.SweepCore
