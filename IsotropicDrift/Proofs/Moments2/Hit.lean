/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import PDEFoundation.Ambient.Basis

/-!
# The hit core: containments, its radius, and the separations

Step 1 and the start of Step 2 of the proof of `p.moments` (Section 14):
a merge output contains its inputs, so the candidate of a core contains the ball of radius `u_b`
about it and the group contains the ball of radius `2L^{-1/4}r_b` about the candidate; a core
contains the ball `B̄_{2.3 r'_q}(y_q)` of a record; the cores of the final merge are `6`-separated.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A retained merge output contains an input ball, with its ancestry (Section 13). -/
theorem mom_merge_input {ι : Type*} {D : ℝ} {W : ℕ} {F : Set (MBall d ι)} (n : ℕ)
    {M : MBall d ι} (hM : M ∈ mergeRoundsFn D W F n) : ∃ B ∈ F, B.carrier ⊆ M.carrier := by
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

/-- Every tag of a retained merge output comes from an input ball contained in the output. -/
theorem mom_merge_input_of_tag {ι : Type*} {D : ℝ} {W : ℕ} {F : Set (MBall d ι)} (n : ℕ)
    {M : MBall d ι} (hM : M ∈ mergeRoundsFn D W F n) {t : ι} (ht : t ∈ M.ancestry) :
    ∃ B ∈ F, t ∈ B.ancestry ∧ B.carrier ⊆ M.carrier := by
  induction n generalizing M with
  | zero => exact ⟨M, hM, ht, Subset.rfl⟩
  | succ n ih =>
      obtain ⟨B, hB, _, h⟩ := hM
      rcases h with ⟨_, rfl⟩ | ⟨_, hm⟩
      · exact ih hB ht
      · rw [hm.2.2] at ht
        obtain ⟨C, hC, ht⟩ := mem_iUnion₂.mp ht
        obtain ⟨E, hE, htE, hEC⟩ := ih (joinComponent_subset hB hC) ht
        refine ⟨E, hE, htE, hEC.trans fun x hx => ?_⟩
        exact hm.1.1 (mem_iUnion₂.mpr ⟨C, hC, hx⟩)

/-- Containment of closed Euclidean balls in terms of centres and radii. -/
theorem mom_closedEBall_dist (hd : 0 < d) {x y : Vec d} {u r : ℝ} (hu : 0 ≤ u)
    (h : closedEBall y u ⊆ closedEBall x r) : vecEuclideanNorm (y - x) + u ≤ r := by
  have key (e : Vec d) (he : vecEuclideanNorm e = 1)
      (hn : vecEuclideanNorm (y + u • e - x) = vecEuclideanNorm (y - x) + u) :
      vecEuclideanNorm (y - x) + u ≤ r := by
    have hmem : y + u • e ∈ closedEBall y u := by
      change vecEuclideanNorm (y + u • e - y) ≤ u
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, he, mul_one, abs_of_nonneg hu]
    exact hn ▸ h hmem
  by_cases hyx : y - x = 0
  · refine key (basisVec ⟨0, hd⟩) (vecEuclideanNorm_basisVec _) ?_
    have h0 : vecEuclideanNorm (y - x) = 0 := vecEuclideanNorm_eq_zero_iff.mpr hyx
    rw [h0, zero_add, add_sub_right_comm, hyx, zero_add, vecEuclideanNorm_smul,
      vecEuclideanNorm_basisVec, mul_one, abs_of_nonneg hu]
  · have hp : 0 < vecEuclideanNorm (y - x) := vecEuclideanNorm_pos_iff.mpr hyx
    refine key ((vecEuclideanNorm (y - x))⁻¹ • (y - x)) ?_ ?_
    · rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    · have he : y + u • ((vecEuclideanNorm (y - x))⁻¹ • (y - x)) - x =
          (1 + u * (vecEuclideanNorm (y - x))⁻¹) • (y - x) := by
        rw [smul_smul, add_smul, one_smul]; abel
      have hc : 0 ≤ 1 + u * (vecEuclideanNorm (y - x))⁻¹ :=
        add_nonneg zero_le_one (mul_nonneg hu (inv_nonneg.mpr hp.le))
      rw [he, vecEuclideanNorm_smul, abs_of_nonneg hc, add_mul, one_mul,
        inv_mul_cancel_right₀ hp.ne']

/-- An open ball inside a closed ball has the smaller radius. -/
theorem mom_radius_le_of_eBall_subset (hd : 0 < d) {x y : Vec d} {s r : ℝ} (hs : 0 < s)
    (h : eBall x s ⊆ closedEBall y r) : s ≤ r := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases lt_or_ge t 0 with h0 | h0
  · have hx : x ∈ closedEBall y r := h (by
      change vecEuclideanNorm (x - x) < s
      rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl])
    exact h0.le.trans ((vecEuclideanNorm_nonneg _).trans hx)
  · have hsub : closedEBall x t ⊆ closedEBall y r :=
      fun z hz => h (show vecEuclideanNorm (z - x) < s from lt_of_le_of_lt hz ht)
    exact le_trans (le_add_of_nonneg_left (vecEuclideanNorm_nonneg _))
      (mom_closedEBall_dist hd h0 hsub)

/-- The radius `u_b = max{r_{b-1}^{2.1τ} r_{b-9}, r_{b-1}^{.20τ} r_core}` with `b = n + 1`
(Section 14), the radius of the candidate input about a core (Section 13). -/
@[expose] noncomputable def momU (p : ConstructionParams d) (n : ℕ) (rc : ℝ) : ℝ :=
  max (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))
    (p.S.r n ^ (0.20 * p.K.tau p.α) * rc)

/-- A candidate contains the closed ball of radius `u_b` about each of its cores. -/
theorem mom_candidate_contains (c : RepairCtx d) {A : Set (Record d)} {n : ℕ} {ξ : CandBall d}
    (hξ : ξ ∈ c.candidates A n) {co : CoreBall d} (hco : co ∈ ξ.ancestry) :
    closedEBall co.center (momU c.p n co.radius) ⊆ closedEBall ξ.center ξ.radius := by
  obtain ⟨B, hB, htag, hsub⟩ := mom_merge_input_of_tag _ hξ hco
  obtain ⟨co', _, rfl⟩ := hB
  have he : co = co' := mem_singleton_iff.mp htag
  subst he
  exact hsub

/-- A group contains the ball `B̄_{2L^{-1/4}r_b}` about each of its candidates. -/
theorem mom_group_contains (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry) :
    closedEBall ξ.center (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) ⊆
      closedEBall γ.center γ.radius := by
  have hg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  obtain ⟨B, hB, htag, hsub⟩ := mom_merge_input_of_tag _ hg hξ
  obtain ⟨_, ξ', _, _, _, rfl⟩ := hB
  have he : ξ = ξ' := mem_singleton_iff.mp htag
  subst he
  exact hsub

private theorem mom_active_isRecord {c : RepairCtx d} {q : Record d} {n : ℕ}
    (hq : q ∈ c.activeAfter n) : c.IsRecord q := by
  induction n with
  | zero => exact hq.2
  | succ n ih =>
      rcases hq with hq | hq
      · exact hq.2
      · exact ih hq.1

/-- Every ball of the core merges contains an input ball `B̄_{2.3 r'_q}(y_q)` (Section 13). -/
theorem mom_coresAfter_input (c : RepairCtx d) (A : Set (Record d)) (n i : ℕ) :
    ∀ co ∈ c.coresAfter A n i, ∃ B ∈ c.coreInputs A n, B.carrier ⊆ co.carrier := by
  induction i with
  | zero => exact fun co hco => mom_merge_input _ hco
  | succ i ih =>
      intro co hco
      obtain ⟨hm, q, hq⟩ := hco
      obtain ⟨B, hB, htag, hsub⟩ := mom_merge_input_of_tag _ hm hq
      rcases hB with ⟨co', hco', rfl⟩ | ⟨β, _, _, rfl⟩
      · obtain ⟨E, hE, h⟩ := ih co' hco'
        exact ⟨E, hE, h.trans hsub⟩
      · exact absurd (mem_singleton_iff.mp htag) Sum.inl_ne_inr

/-- "A core contains a ball `B̄_{2.3r'_q}(y_q)` with `r'_q ≥ b_{b-9}`" (Section 14),
so its radius is at least `2.3 b_{b-9}`. -/
theorem mom_core_radius (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {co : CoreBall d}
    (hco : co ∈ c.cores (c.activeAfter n) n) : 2.3 * c.bRad (n + 1 - 9) ≤ co.radius := by
  obtain ⟨B, hB, hsub⟩ := mom_coresAfter_input c _ n _ co hco
  obtain ⟨q, hqA, hdate, _, y, r, hleast, rfl⟩ := hB
  have hrec := mom_active_isRecord hqA
  obtain ⟨x, _, hS⟩ := hrec.1
  have hx : x ∈ (q.sites : Set (Vec d)) := by
    rw [hS]; exact Relation.ReflTransGen.refl
  have hrpos (k : ℕ) : 0 < c.p.S.r k := hierarchy_radius_pos c.p.S k
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hbpos : 0 < c.bRad q.date := mul_pos (mul_pos (by norm_num) hsd) (hrpos _)
  have hr : c.bRad q.date ≤ r := by
    refine mom_radius_le_of_eBall_subset hd (x := x) (y := y) hbpos fun z hz => ?_
    exact hleast.1 (mem_iUnion₂.mpr ⟨x, hx, hz⟩)
  have hmono : c.bRad (n + 1 - 9) ≤ c.bRad q.date :=
    mul_le_mul_of_nonneg_left (hierarchy_radius_mono c.p.S (by omega))
      (mul_nonneg (by norm_num) hsd.le)
  have hr0 : 0 ≤ 2.3 * r := mul_nonneg (by norm_num) (hbpos.le.trans hr)
  have hdist := mom_closedEBall_dist hd (x := co.center) (y := y) (u := 2.3 * r)
    (r := co.radius) hr0 hsub
  have h := mul_le_mul_of_nonneg_left (hmono.trans hr) (by norm_num : (0 : ℝ) ≤ 2.3)
  linarith only [hdist, h, vecEuclideanNorm_nonneg (y - co.center)]

/-- In particular the radius of a core is at least `20√d` (Section 14). -/
theorem mom_core_radius_large (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {co : CoreBall d}
    (hco : co ∈ c.cores (c.activeAfter n) n) : 20 * Real.sqrt d ≤ co.radius := by
  refine le_trans ?_ (mom_core_radius hd c hco)
  have h1 := hierarchy_radius_one_le c.p.S (n + 1 - 9)
  have h : 20 * Real.sqrt d * 1 ≤ 2.3 * (66 * Real.sqrt d) * c.p.S.r (n + 1 - 9) := by
    refine mul_le_mul ?_ h1 zero_le_one (by positivity)
    nlinarith only [Real.sqrt_nonneg (d : ℝ)]
  rw [mul_one] at h
  unfold RepairCtx.bRad
  linarith only [h]

/-- Two points of the closed unit cube are within `√d`. -/
theorem mom_unit_cube_dist {z : Fin d → ℤ} {x y : Vec d}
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

/-- `□̄_z ⊆ B_{3.7 r_core}(y)` for a core hitting `□̄_z` (Section 14). -/
theorem mom_unit_cube_subset_core (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {co : CoreBall d}
    (hco : co ∈ c.cores (c.activeAfter n) n) {z : Fin d → ℤ}
    (hit : (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty) :
    closure (cube (latticePoint z) 1) ⊆ eBall co.center (3.7 * co.radius) := by
  intro x hx
  obtain ⟨w, hw, hwb⟩ := hit
  have hr := mom_core_radius_large hd c hco
  have h1 := mom_unit_cube_dist hx hw
  have hwb' : vecEuclideanNorm (w - co.center) < 3.65 * co.radius := hwb
  have htri := norm_sub_triangle x w co.center
  change vecEuclideanNorm (x - co.center) < 3.7 * co.radius
  linarith only [htri, h1, hwb', hr, Real.sqrt_nonneg (d : ℝ)]

/-- The core-merge outputs are `6`-separated (Section 13). -/
theorem mom_cores_isolated (c : RepairCtx d) (A : Set (Record d)) (n : ℕ) :
    IsIsolated 6 (c.cores A n) := by
  unfold RepairCtx.cores
  cases n + 1 - max 9 (n - 3) with
  | zero =>
      refine mergeOutput_isolated_of_pos_weight (D := 6) (W := c.p.capW0 n) fun B hB => ?_
      obtain ⟨q, _, _, _, y, r, _, rfl⟩ := hB
      exact le_rfl
  | succ i =>
      have h : IsIsolated 6 (mergeOutput 6 (c.p.capW1 n)
          ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
              c.coresAfter A n i ∪
            {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + i ∧
              b = RepairCtx.labelBall β})) := by
        refine mergeOutput_isolated_of_pos_weight (D := 6) (W := c.p.capW1 n) fun B hB => ?_
        rcases hB with ⟨co, _, rfl⟩ | ⟨β, _, _, rfl⟩
        · exact le_rfl
        · exact le_rfl
      exact h.mono (sep_subset _ _)

end IsotropicDrift.Construction

end
