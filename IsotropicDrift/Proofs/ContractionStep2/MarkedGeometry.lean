/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import Mathlib.Topology.MetricSpace.Thickening
import IsotropicDrift.Proofs.ContractionStep2.Strips

/-! # The marked set used for sensitivity on a parent cube (Section 10) -/

public section

open PDE Set MeasureTheory Metric
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Apply the marked-closure estimate to the closed interface strip. The
marked and unmarked endpoint lists satisfy (S1), and the marked set has the
required volume fraction. -/
theorem marked_closure_tiling_strip (y : Vec d) (x : ι → Vec d)
    {L R b : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hR : 0 < R - 4 * b)
    (hsub : ∀ i, cube (x i) R ⊆ cube y L)
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => cube (x i) R)))
    (hfull : volume (cube y L \ ⋃ i, cube (x i) R) = 0)
    {H : Set (Label d)} (n : ℕ) (I : Finset (Label d)) (hI : (I : Set (Label d)) ⊆ H)
    (hwidth : 36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k ≤ b)
    (hInterior : ∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube y L)
    (hMark : ∀ seed : Set (Vec d), IsClosed seed →
      let F := markedClosure H n seed
      let M := markedLabels H n seed
      IsClosed F ∧ seed ⊆ F ∧
      (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
      (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
      (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
      ∀ (x : Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
        let W := cube x R
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
        (∀ β ∈ (I : Set (Label d)) ∩ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
        (∀ β ∈ (I : Set (Label d)) \ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W))) :
    let W := cube y L
    let seed := cthickening b (⋃ i, frontier (cube (x i) R))
    let F := markedClosure H n seed ∩ closure W
    IsClosed F ∧ W ∩ seed ⊆ F ∧ F ⊆ closure W ∧
      (volume F).toReal / (volume W).toReal ≤ 4 * (d : ℝ) * b / R ∧
      ∃ Im Iu : Finset (Label d), (Im : Set (Label d)) ∪ Iu = I ∧
        (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ W) ∧
        (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ F) := by
  classical
  intro W seed F
  let M := markedLabels H n seed
  obtain ⟨hclosed, hss, hd, _, _, hS1⟩ := hMark seed isClosed_cthickening
  obtain ⟨hm, hu⟩ := hS1 y L hL I hI hInterior
  refine ⟨hclosed.inter isClosed_closure, fun z hz => ⟨hss hz.2, subset_closure hz.1⟩,
    inter_subset_right, ?_, ?_⟩
  · have hdist : ∀ z ∈ markedClosure H n seed, eucInfDist z seed ≤ ENNReal.ofReal b :=
      fun z hz => (hd z hz).trans (ENNReal.ofReal_le_ofReal hwidth)
    have hthick := subset_thicker_strip_of_eucInfDist hb hb hdist
    rw [← two_mul] at hthick
    have hc : F ⊆ closure W ∩ cthickening (2 * b) (⋃ i, frontier (cube (x i) R)) :=
      fun z hz => ⟨hz.2, hthick hz.1⟩
    have h := volume_fraction_le_of_subset_tiling_strip y x hL
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
      (show 0 < R - 2 * (2 * b) by linarith only [hR]) hsub hdisj hfull hc
    exact h.trans_eq (by ring)
  · refine ⟨I.filter (· ∈ M), I.filter (· ∉ M), ?_, ?_, ?_⟩
    · ext β
      simp only [mem_union, Finset.mem_coe, Finset.mem_filter]
      by_cases h : β ∈ M <;> simp only [h, not_true_eq_false, not_false_eq_true,
        and_true, and_false, or_false, false_or]
    · intro β hβ
      exact hm β (Finset.mem_filter.mp hβ)
    · intro β hβ
      exact hu β (Finset.mem_filter.mp hβ)

end IsotropicDrift.Construction
