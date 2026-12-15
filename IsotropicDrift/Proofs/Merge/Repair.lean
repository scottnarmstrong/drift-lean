/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Finite candidate ancestries and disjoint repair balls
-/

public section

namespace IsotropicDrift.Construction

open Set

variable {d : ℕ} {ι : Type*}

private theorem mergeRoundsFn_finite_ancestry {F : Set (MBall d ι)} {D : ℝ} {W : ℕ}
    (hF : ∀ B ∈ F, 1 ≤ B.weight ∧ B.ancestry.Finite) (j : ℕ) :
    ∀ M ∈ mergeRoundsFn D W F j, 1 ≤ M.weight ∧ M.ancestry.Finite := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    intro M hM
    obtain ⟨B, hB, hc, hB'⟩ := hM
    let S := joinComponent D (mergeRoundsFn D W F j) B
    have hpos (A : MBall d ι) (hA : A ∈ S) : 1 ≤ A.weight :=
      (ih A (joinComponent_subset hB hA)).1
    have hfin := Set.finite_of_encard_le_coe (encard_le_of_not_overCap hpos hc)
    obtain ⟨_, hw, ha⟩ := mergeRound_seed_data hfin hB'
    have hb := weight_add_ncard_sub_one_le_sum hfin hpos (A := B) mem_joinComponent_self
    have hB1 := (ih B hB).1
    rw [← hw] at hb
    exact ⟨by omega, ha.symm ▸ hfin.biUnion (fun A hA => (ih A (joinComponent_subset hB hA)).2)⟩

/-- The candidates of a group have finitely many cores, so that "weighted by their
numbers of cores" (Section 13) is a natural number. -/
theorem candidate_cores_finite (c : RepairCtx d) (A : Set (Record d)) (n : ℕ)
    (α : CandBall d) (hα : α ∈ c.candidates A n) : α.ancestry.Finite := by
  have hF : ∀ B ∈ c.candInputs A n, 1 ≤ B.weight ∧ B.ancestry.Finite := by
    rintro B ⟨co, _, rfl⟩
    exact ⟨le_rfl, finite_singleton co⟩
  exact (mergeRoundsFn_finite_ancestry hF _ α hα).2

/-- Distinct groups have disjoint repair balls. Each qualifying candidate contributes a
positive weight, so the merge output is isolated. -/
theorem RepairCtx.groups_pairwiseDisjoint_repairBall (c : RepairCtx d) (A : Set (Record d)) (n : ℕ) :
    (c.groups A n).PairwiseDisjoint repairBall := by
  have hpos : ∀ B ∈ c.groupInputs A n, 1 ≤ B.weight := by
    rintro B ⟨_, α, hα, hqual, _, rfl⟩
    obtain ⟨co, hco, _⟩ := hqual
    exact Nat.succ_le_iff.mpr ((ncard_pos (candidate_cores_finite c A n α hα)).mpr ⟨co, hco⟩)
  have hi := mergeOutput_isolated_of_pos_weight (D := 4) (W := c.p.capW0 n) hpos
  intro γ hγ γ' hγ' hne
  have hj := hi hγ hγ' hne
  apply disjoint_left.mpr
  intro x hx hx'
  change PDE.vecEuclideanNorm (x - γ.center) < 2 * γ.radius at hx
  change PDE.vecEuclideanNorm (x - γ'.center) < 2 * γ'.radius at hx'
  have ht := norm_sub_triangle γ.center x γ'.center
  rw [PDE.vecEuclideanNorm_sub_comm γ.center x] at ht
  have h₁ := PDE.vecEuclideanNorm_nonneg (x - γ.center)
  have h₂ := PDE.vecEuclideanNorm_nonneg (x - γ'.center)
  apply hj
  change PDE.vecEuclideanNorm (γ.center - γ'.center) ≤ 4 * (γ.radius + γ'.radius)
  linarith only [hx, hx', ht, h₁, h₂]

end IsotropicDrift.Construction
