/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Proofs.Hierarchy.Coverage
import PDEFoundation.Ambient.Basis

/-! # Ancestry and uniqueness for a repair ball meeting the observation cube (Section 14) -/

public section

open Set PDE
open scoped BigOperators

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem mergeRoundsFn_contains_input {ι : Type*} {D : ℝ} {W : ℕ}
    {F : Set (MBall d ι)} (n : ℕ) {M : MBall d ι} (hM : M ∈ mergeRoundsFn D W F n) :
    ∃ B ∈ F, B.carrier ⊆ M.carrier := by
  induction n generalizing M with
  | zero => exact ⟨M, hM, Subset.rfl⟩
  | succ n ih =>
      obtain ⟨B, hB, _, h⟩ := hM
      obtain ⟨C, hC, hCB⟩ := ih hB
      refine ⟨C, hC, hCB.trans ?_⟩
      rcases h with ⟨_, rfl⟩ | ⟨_, hm⟩
      · exact Subset.rfl
      · intro x hx
        exact hm.1.1 (mem_iUnion₂.mpr ⟨B, mem_joinComponent_self, hx⟩)

/-- Every tag of a retained merge output originates in an input ball. -/
theorem mergeRoundsFn_tag {ι : Type*} {D : ℝ} {W : ℕ} {F : Set (MBall d ι)}
    (n : ℕ) {M : MBall d ι} (hM : M ∈ mergeRoundsFn D W F n)
    {tag : ι} (htag : tag ∈ M.ancestry) : ∃ B ∈ F, tag ∈ B.ancestry := by
  induction n generalizing M with
  | zero => exact ⟨M, hM, htag⟩
  | succ n ih =>
      obtain ⟨B, hB, _, h⟩ := hM
      rcases h with ⟨_, rfl⟩ | ⟨_, hm⟩
      · exact ih hB htag
      · rw [hm.2.2] at htag
        obtain ⟨C, hC, htag⟩ := mem_iUnion₂.mp htag
        exact ih (joinComponent_subset hB hC) htag

private theorem radius_le_of_carrier_subset {ι : Type*} {B C : MBall d ι}
    (i : Fin d) (hB : 0 ≤ B.radius) (hBC : B.carrier ⊆ C.carrier) : B.radius ≤ C.radius := by
  let v : PDE.Vec d := B.radius • basisVec i
  have hv : vecEuclideanNorm v = B.radius := by
    rw [show v = B.radius • basisVec i from rfl, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec,
      abs_of_nonneg hB, mul_one]
  have hp : B.center + v ∈ B.carrier := by
    change vecEuclideanNorm (B.center + v - B.center) ≤ B.radius
    rw [add_sub_cancel_left, hv]
  have hm : B.center - v ∈ B.carrier := by
    change vecEuclideanNorm (B.center - v - B.center) ≤ B.radius
    rw [sub_sub_cancel_left, vecEuclideanNorm_neg, hv]
  have h := norm_sub_triangle (B.center + v) C.center (B.center - v)
  have he : B.center + v - (B.center - v) = (2 : ℝ) • v := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, vecEuclideanNorm_smul, hv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    vecEuclideanNorm_sub_comm C.center (B.center - v)] at h
  have h₁ : vecEuclideanNorm (B.center + v - C.center) ≤ C.radius := hBC hp
  have h₂ : vecEuclideanNorm (B.center - v - C.center) ≤ C.radius := hBC hm
  linarith only [h, h₁, h₂]

private theorem group_input_pos (c : RepairCtx d) (A : Set (Record d)) (n : ℕ)
    (hCand : ∀ ξ ∈ c.candidates A n, ξ.ancestry.Finite)
    {B : GroupBall d} (hB : B ∈ c.groupInputs A n) : 1 ≤ B.weight := by
  obtain ⟨_, ξ, hξ, ⟨co, hco, _⟩, _, rfl⟩ := hB
  exact Nat.succ_le_iff.mpr ((ncard_pos (hCand ξ hξ)).mpr ⟨co, hco⟩)

private theorem radius_le_group {c : RepairCtx d} {n : ℕ} {γ : GroupBall d}
    (hd : 0 < d) (hγ : γ ∈ c.groups (c.activeAfter n) n) :
    2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) ≤ γ.radius := by
  obtain ⟨B, hB, hBC⟩ := mergeRoundsFn_contains_input _ hγ
  have he : B.radius = 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hB
    rfl
  rw [← he]
  exact radius_le_of_carrier_subset ⟨0, hd⟩
    (by rw [he]; unfold ScaleParameters.bigL ScaleParameters.r; positivity) hBC

private theorem input_radius_ge_previous (p : ConstructionParams d) (n : ℕ) :
    2 * p.S.r n ≤ 2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) := by
  have hr := hierarchy_radius_pos p.S n
  have hL : 1 ≤ p.S.bigL n := by
    unfold ScaleParameters.bigL
    exact (one_le_div hr).mpr (hierarchy_radius_mono p.S (Nat.le_succ n))
  have he : p.S.r (n + 1) = p.S.bigL n * p.S.r n := by
    rw [ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne']
  have hpow : 1 ≤ p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.bigL n := by
    calc
      _ = p.S.bigL n ^ (3 / 4 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (p.S.bigL n)]
        rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
        norm_num
      _ ≥ 1 := Real.one_le_rpow hL (by norm_num)
  calc
    _ ≤ 2 * (p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.bigL n) * p.S.r n :=
      mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)) hr.le
    _ = _ := by
      conv_rhs => rw [he]
      ring

private theorem unit_cube_distance {z : Fin d → ℤ} {x y : PDE.Vec d}
    (hx : x ∈ closure (cube (latticePoint z) 1)) (hy : y ∈ closure (cube (latticePoint z) 1)) :
    vecEuclideanNorm (x - y) ≤ Real.sqrt d := by
  rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos] at hx hy
  have hnorm : ‖x - y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hi := hx i (mem_univ i)
    have hj := hy i (mem_univ i)
    exact ⟨by linarith only [hi.1, hj.2], by linarith only [hi.2, hj.1]⟩
  exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hnorm)

private theorem not_two_groups_meet (hd : 0 < d) {c : RepairCtx d} {n : ℕ}
    (hsize : Real.sqrt d ≤ c.p.S.r n) {z : Fin d → ℤ} {γ γ' : GroupBall d}
    (hg : γ ∈ c.groups (c.activeAfter n) n) (hg' : γ' ∈ c.groups (c.activeAfter n) n)
    (hx : (closure (cube (latticePoint z) 1) ∩ repairBall γ).Nonempty)
    (hy : (closure (cube (latticePoint z) 1) ∩ repairBall γ').Nonempty) : γ' = γ := by
  by_contra hne
  let A := c.activeAfter n
  have hiso : IsIsolated 4 (c.groups A n) :=
    mergeOutput_isolated_of_pos_weight (D := 4) (W := c.p.capW0 n)
      (fun B hB => group_input_pos c A n (candidate_cores_finite c A n) (B := B) hB)
  have hnot := hiso hg' hg hne
  have hrad := (input_radius_ge_previous c.p n).trans (radius_le_group hd hg)
  have hrad' := (input_radius_ge_previous c.p n).trans (radius_le_group hd hg')
  obtain ⟨x, hx, hxγ⟩ := hx
  obtain ⟨y, hy, hyγ⟩ := hy
  have hgap := unit_cube_distance hy hx
  have hy' : vecEuclideanNorm (y - γ'.center) < 2 * γ'.radius := hyγ
  have hx' : vecEuclideanNorm (x - γ.center) < 2 * γ.radius := hxγ
  have htri := norm_sub_triangle γ'.center y γ.center
  rw [vecEuclideanNorm_sub_comm γ'.center y] at htri
  have htri' := norm_sub_triangle y x γ.center
  apply hnot
  change vecEuclideanNorm (γ'.center - γ.center) ≤ 4 * (γ'.radius + γ.radius)
  linarith only [htri, htri', hgap, hx', hy', hrad, hrad', hsize,
    hierarchy_radius_pos c.p.S n]

/-- Only one admitted repair ball can meet the closed observation cube. -/
theorem contactGroup_unique {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {j : ℕ} (hd : 0 < d) (hsize : Real.sqrt d ≤ p.S.r (j - 1))
    (z : Fin d → ℤ) {ω : Realization d} (hω : ω ∈ contactEvent p kit run j z) :
    ∃! γ, γ ∈ contactGroups p kit run j z ω := by
  let c := RepairCtx.ofRun p (good p kit run) run ω
  let n := j - 1
  let B := closure (cube (latticePoint z) 1)
  change ({γ ∈ c.admitted n | (B ∩ repairBall γ).Nonempty} : Set (GroupBall d)).Nonempty at hω
  obtain ⟨γ, hγ, hx⟩ := hω
  refine ⟨γ, ⟨hγ, hx⟩, ?_⟩
  intro γ' hγ'
  change γ' ∈ c.admitted n ∧ (B ∩ repairBall γ').Nonempty at hγ'
  have hg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hg' : γ' ∈ c.groups (c.activeAfter n) n := hγ'.1.2.1
  exact not_two_groups_meet hd (c := c) (n := n) hsize (z := z) hg hg' hx hγ'.2

/-- Every core of a group is an output of the core merges, and at least one candidate
in an admitted group qualifies. -/
theorem contactGroup_candidate_data {c : RepairCtx d} {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) :
    (∀ ξ ∈ γ.ancestry, ξ ∈ c.candidates (c.activeAfter n) n ∧ Qualifies n ξ) ∧
    (∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n) ∧
    (groupRecords γ ∩ {q | q.date + 9 = n + 1}).Nonempty := by
  let A := c.activeAfter n
  have hg : γ ∈ c.groups A n := hγ.2.1
  have hcan (ξ : CandBall d) (hξ : ξ ∈ γ.ancestry) :
      ξ ∈ c.candidates A n ∧ Qualifies n ξ := by
    obtain ⟨B, hB, hξB⟩ := mergeRoundsFn_tag _ hg hξ
    obtain ⟨_, ξ', hξ', hqual, _, rfl⟩ := hB
    have he : ξ = ξ' := mem_singleton_iff.mp hξB
    subst ξ'
    exact ⟨hξ', hqual⟩
  refine ⟨hcan, ?_, ?_⟩
  · intro co hco
    obtain ⟨ξ, hξ, hco⟩ := mem_iUnion₂.mp hco
    obtain ⟨B, hB, hco'⟩ := mergeRoundsFn_tag _ (hcan ξ hξ).1 hco
    obtain ⟨co', hco'', rfl⟩ := hB
    exact (mem_singleton_iff.mp hco') ▸ hco''
  · -- The seed of each retained component has a qualifying candidate in its ancestry.
    have hne (k : ℕ) (M : GroupBall d)
        (hM : M ∈ mergeRoundsFn 4 (c.p.capW0 n) (c.groupInputs A n) k) : M.ancestry.Nonempty := by
      induction k generalizing M with
      | zero =>
          obtain ⟨_, ξ, _, _, _, rfl⟩ := hM
          exact singleton_nonempty ξ
      | succ k ih =>
          obtain ⟨C, hC, _, h⟩ := hM
          rcases h with ⟨_, rfl⟩ | ⟨_, hm⟩
          · exact ih _ hC
          · obtain ⟨ξ, hξ⟩ := ih C hC
            exact ⟨ξ, hm.2.2.symm ▸ mem_iUnion₂.mpr ⟨C, mem_joinComponent_self, hξ⟩⟩
    obtain ⟨ξ, hξ⟩ := hne _ γ hg
    obtain ⟨co, hco, q, hq, hdate⟩ := (hcan ξ hξ).2
    exact ⟨q, ⟨co, mem_iUnion₂.mpr ⟨ξ, hξ, hco⟩, hq⟩, hdate⟩

end IsotropicDrift.Construction
