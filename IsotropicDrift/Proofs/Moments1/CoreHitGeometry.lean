/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Merge.Reach
import PDEFoundation.Ambient.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Geometry of a core hit (Section 14)

A merge output contains its inputs, so a core `B̄_{r_core}(y)` of a candidate `ξ` lies in the ball
of `ξ`, which is inside the repair ball of the group of `ξ`:
`B̄_{3.7 r_core}(y) ⊆ B_{r̃_ξ}(x_ξ) ⊆ W_γ` (Section 14).
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_triangle' (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  convert vecEuclideanNorm_add_le (x - y) (y - z) using 2
  abel

/-- Closed balls inside closed balls: the gap of the centers plus the small radius is at most the
large radius. -/
theorem closedEBall_subset_norm_add_le (hd : 0 < d) {c₁ c₂ : Vec d} {r₁ r₂ : ℝ} (hr : 0 ≤ r₁)
    (h : closedEBall c₁ r₁ ⊆ closedEBall c₂ r₂) :
    vecEuclideanNorm (c₁ - c₂) + r₁ ≤ r₂ := by
  by_cases hv : c₁ - c₂ = 0
  · let e : Vec d := basisVec ⟨0, hd⟩
    have he : vecEuclideanNorm e = 1 := vecEuclideanNorm_basisVec _
    have hq : c₁ + r₁ • e ∈ closedEBall c₁ r₁ := by
      change vecEuclideanNorm (c₁ + r₁ • e - c₁) ≤ r₁
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, he, abs_of_nonneg hr, mul_one]
    have h2 := h hq
    change vecEuclideanNorm (c₁ + r₁ • e - c₂) ≤ r₂ at h2
    have : c₁ + r₁ • e - c₂ = r₁ • e := by
      rw [add_sub_right_comm, hv, zero_add]
    rw [this, vecEuclideanNorm_smul, he, abs_of_nonneg hr, mul_one] at h2
    rw [hv, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    linarith only [h2]
  · have hn : 0 < vecEuclideanNorm (c₁ - c₂) := vecEuclideanNorm_pos_iff.mpr hv
    set n := vecEuclideanNorm (c₁ - c₂) with hndef
    have hq : c₁ + (r₁ / n) • (c₁ - c₂) ∈ closedEBall c₁ r₁ := by
      change vecEuclideanNorm (c₁ + (r₁ / n) • (c₁ - c₂) - c₁) ≤ r₁
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg (by positivity)]
      rw [← hndef]
      field_simp
      exact le_rfl
    have h2 := h hq
    change vecEuclideanNorm (c₁ + (r₁ / n) • (c₁ - c₂) - c₂) ≤ r₂ at h2
    have : c₁ + (r₁ / n) • (c₁ - c₂) - c₂ = (1 + r₁ / n) • (c₁ - c₂) := by
      rw [add_smul, one_smul]; abel
    rw [this, vecEuclideanNorm_smul, abs_of_nonneg (by positivity), ← hndef] at h2
    have h3 : (1 + r₁ / n) * n = n + r₁ := by field_simp
    linarith only [h2, h3]

/-- Every tag of a retained merge ball is in an input ball contained in it. -/
theorem mergeRoundsFn_tag_carrier {ι : Type*} {D : ℝ} {W : ℕ} {F : Set (MBall d ι)} (n : ℕ)
    {M : MBall d ι} (hM : M ∈ mergeRoundsFn D W F n) {tag : ι} (htag : tag ∈ M.ancestry) :
    ∃ B ∈ F, tag ∈ B.ancestry ∧ B.carrier ⊆ M.carrier := by
  induction n generalizing M with
  | zero => exact ⟨M, hM, htag, Subset.rfl⟩
  | succ n ih =>
      obtain ⟨B, hB, _, h⟩ := hM
      rcases h with ⟨_, rfl⟩ | ⟨_, hm⟩
      · exact ih hB htag
      · rw [hm.2.2] at htag
        obtain ⟨C, hC, htag⟩ := mem_iUnion₂.mp htag
        obtain ⟨B', hB', htB', hsub⟩ := ih (joinComponent_subset hB hC) htag
        refine ⟨B', hB', htB', hsub.trans ?_⟩
        intro x hx
        exact hm.1.1 (mem_iUnion₂.mpr ⟨C, hC, hx⟩)

namespace RepairCtx

variable (c : RepairCtx d)

/-- A core of a candidate: its input ball lies in the ball of the candidate (Section 14). -/
theorem candidate_core_ball (hd : 0 < d) {n : ℕ} {ξ : CandBall d}
    (hξ : ξ ∈ c.candidates (c.activeAfter n) n) {co : CoreBall d} (hco : co ∈ ξ.ancestry)
    (hpos : 0 < co.radius) :
    vecEuclideanNorm (co.center - ξ.center) +
        max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
          (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius) ≤ ξ.radius := by
  obtain ⟨B, hB, hcoB, hsub⟩ := mergeRoundsFn_tag_carrier _ hξ hco
  obtain ⟨co', hco', rfl⟩ := hB
  have hcc : co = co' := by simpa using hcoB
  subst hcc
  have hu : 0 ≤ max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
      (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius) := by
    refine (le_max_of_le_right ?_)
    have : 0 < c.p.S.r n := by unfold ScaleParameters.r; positivity
    positivity
  exact closedEBall_subset_norm_add_le hd hu hsub

/-- The ball of a candidate of an admitted group lies in the candidate's input of the group
merge (Section 14). -/
theorem group_candidate_ball (hd : 0 < d) {n : ℕ} {γ : GroupBall d} (hγ : γ ∈ c.admitted n)
    {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry) :
    vecEuclideanNorm (ξ.center - γ.center) + 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) ≤
      γ.radius := by
  obtain ⟨B, hB, hξB, hsub⟩ := mergeRoundsFn_tag_carrier _ hγ.2.1 hξ
  obtain ⟨_, α, _, _, _, rfl⟩ := hB
  have hξα : ξ = α := by simpa using hξB
  subst hξα
  have hr : 0 ≤ 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
    unfold ScaleParameters.bigL ScaleParameters.r; positivity
  exact closedEBall_subset_norm_add_le hd hr hsub

end RepairCtx

end IsotropicDrift.Construction

end
