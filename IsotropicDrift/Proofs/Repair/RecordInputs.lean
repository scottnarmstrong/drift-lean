/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Merge.Enclosing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The record inputs of the first core merge

The local finiteness at Section 13 follows from separation of raw clusters at each date (Section 13)
and from the radius bound on their least enclosing balls.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {c : RepairCtx d}

private theorem isRecord_of_activeAfter {q : Record d} {n : ℕ} (hq : q ∈ c.activeAfter n) :
    c.IsRecord q := by
  induction n with
  | zero => exact hq.2
  | succ n ih =>
    rcases (show q ∈ c.recordsOfDate (n + 1) ∪
        staysFrom (c.activeAfter n) n (c.admittedWith (c.activeAfter n) n) from hq) with h | h
    · exact h.2
    · exact ih h.1

private theorem rawSites_seed {h : ℕ} {S : Set (PDE.Vec d)} (hS : c.IsRawSites h S) :
    S.Nonempty := by
  obtain ⟨x, _, rfl⟩ := hS
  exact ⟨x, Relation.ReflTransGen.refl⟩

private theorem cluster_nonempty {q : Record d} (hq : c.IsRecord q)
    (hb : 0 < c.bRad q.date) : (c.cluster q).Nonempty := by
  obtain ⟨x, hx⟩ := rawSites_seed hq.1
  refine ⟨x, mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
  change PDE.vecEuclideanNorm (x - x) < c.bRad q.date
  simpa only [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] using hb

private theorem isLeastBallOf_bounds {q : Record d} {y : PDE.Vec d} {r : ℝ} (hq : c.IsRecord q)
    (hb : 0 < c.bRad q.date) (hy : c.IsLeastBallOf q y r) : 0 ≤ r ∧ r ≤ c.aRad q.date := by
  obtain ⟨x, hx⟩ := cluster_nonempty hq hb
  exact ⟨(PDE.vecEuclideanNorm_nonneg _).trans (hy.1 hx), hy.2 x _ (fun z hz => hq.2 z hz x hx)⟩

private theorem isLeastBallOf_unique {q : Record d} {y z : PDE.Vec d} {r s : ℝ}
    (hq : c.IsRecord q) (hb : 0 < c.bRad q.date)
    (hy : c.IsLeastBallOf q y r) (hz : c.IsLeastBallOf q z s) :
    (y, r) = (z, s) := by
  obtain ⟨_, _, huniq⟩ := minEnclosingBall_existsUnique (c.cluster q)
    (cluster_nonempty hq hb) ((closedEBall_isBounded y r).subset hy.1)
  exact (huniq _ hy).trans (huniq _ hz).symm

private theorem rawSites_separation {h : ℕ} {S T : Set (PDE.Vec d)}
    (hS : c.IsRawSites h S) (hT : c.IsRawSites h T) (hne : S ≠ T)
    {x y : PDE.Vec d} (hx : x ∈ S) (hy : y ∈ T) :
    2 * c.bRad h ≤ PDE.vecEuclideanNorm (x - y) := by
  let R (a b : PDE.Vec d) := a ∈ c.failureSites h ∧ b ∈ c.failureSites h ∧
    PDE.vecEuclideanNorm (a - b) < 2 * c.bRad h
  have hsym {a b} (hab : R a b) : R b a := by
    have h := hab.2.2
    rw [PDE.vecEuclideanNorm_sub_comm] at h
    exact ⟨hab.2.1, hab.1, h⟩
  have hrev {a b} (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (hsym hbc)
  have hsite {a b} (ha : a ∈ c.failureSites h) (hab : Relation.ReflTransGen R a b) :
      b ∈ c.failureSites h := by
    rcases hab.cases_tail with h | ⟨_, _, hr⟩
    · exact h ▸ ha
    · exact hr.2.1
  obtain ⟨a, ha, rfl⟩ := hS
  obtain ⟨b, hb, rfl⟩ := hT
  change Relation.ReflTransGen R a x at hx
  change Relation.ReflTransGen R b y at hy
  by_contra! hxy
  have hab := (hx.tail (show R x y from ⟨hsite ha hx, hsite hb hy, hxy⟩)).trans (hrev hy)
  apply hne
  ext z
  exact ⟨fun hz => (hrev hab).trans hz, fun hz => hab.trans hz⟩

private theorem bRad_pos (c : RepairCtx d) (hd : 0 < d) (h : ℕ) : 0 < c.bRad h := by
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold RepairCtx.bRad ScaleParameters.r
  positivity

private theorem finite_of_bounded_separated {X : Type*} {D : Set X} {f : X → PDE.Vec d}
    {M ε : ℝ} (hε : 0 < ε) (hM : ∀ x ∈ D, ‖f x‖ ≤ M)
    (hsep : D.Pairwise fun x y => ε ≤ dist (f x) (f y)) : D.Finite := by
  obtain ⟨T, hT, hcover⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : PDE.Vec d) M).totallyBounded
      (ε / 2) (half_pos hε)
  have hfinite (y : PDE.Vec d) : {x ∈ D | f x ∈ Metric.ball y (ε / 2)}.Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨hx, hxy⟩ z ⟨hz, hzy⟩
    by_contra hne
    have ht := dist_triangle_right (f x) (f z) y
    have hxy' := Metric.mem_ball.mp hxy
    have hzy' := Metric.mem_ball.mp hzy
    linarith only [hsep hx hz hne, ht, hxy', hzy']
  refine (hT.biUnion fun y _ => hfinite y).subset ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp
    (hcover (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hM x hx)))
  exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩

private theorem finite_coreInputs_centers_date (c : RepairCtx d) (hd : 0 < d)
    (n h : ℕ) (M : ℝ) :
    {B : CoreBall d | ∃ q ∈ c.activeAfter n, q.date = h ∧ ∃ y r,
      c.IsLeastBallOf q y r ∧ B = ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ ∧ ‖B.center‖ ≤ M}.Finite := by
  classical
  let F : Set (CoreBall d) := {B | ∃ q ∈ c.activeAfter n, q.date = h ∧ ∃ y r,
    c.IsLeastBallOf q y r ∧ B = ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ ∧ ‖B.center‖ ≤ M}
  change F.Finite
  have seed (B : F) : ∃ q ∈ c.activeAfter n, q.date = h ∧ ∃ y r,
      c.IsLeastBallOf q y r ∧ B.val = ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ ∧
      ∃ x ∈ q.sites, x ∈ c.cluster q := by
    obtain ⟨q, hq, hdq, y, r, hball, hB, _⟩ := B.property
    obtain ⟨x, hx⟩ := rawSites_seed (isRecord_of_activeAfter hq).1
    refine ⟨q, hq, hdq, y, r, hball, hB, x, hx, mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
    change PDE.vecEuclideanNorm (x - x) < c.bRad q.date
    simpa only [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] using bRad_pos c hd q.date
  choose q hq hdq y r hball hB x hx hcluster using seed
  apply Set.finite_coe_iff.mp
  apply Set.finite_univ_iff.mp
  refine finite_of_bounded_separated (f := x) (M := M + c.aRad h)
    (ε := c.bRad h / Real.sqrt d) (div_pos (bRad_pos c hd h) (Real.sqrt_pos.2 (Nat.cast_pos.mpr hd)))
    ?_ ?_
  · intro B _
    have hy : ‖y B‖ ≤ M := by
      obtain ⟨_, _, _, _, _, _, _, hcenter⟩ := B.property
      rwa [hB B] at hcenter
    have hball' := (hball B).1 (hcluster B)
    have hr := (isLeastBallOf_bounds (isRecord_of_activeAfter (hq B))
      (bRad_pos c hd _) (hball B)).2
    rw [hdq B] at hr
    have hdist : ‖x B - y B‖ ≤ r B := (PDE.norm_le_vecEuclideanNorm _).trans hball'
    calc
      ‖x B‖ ≤ ‖x B - y B‖ + ‖y B‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x B - y B) (y B)
      _ ≤ M + c.aRad h := by linarith only [hy, hr, hdist]
  · intro B _ C _ hne
    have hqne : q B ≠ q C := by
      intro heq
      have he := isLeastBallOf_unique (isRecord_of_activeAfter (hq B))
        (bRad_pos c hd _) (hball B) (heq.symm ▸ hball C)
      apply hne
      apply Subtype.ext
      obtain ⟨hey, her⟩ := Prod.mk.inj he
      rw [hB B, hB C, hey, her, heq]
    have hsne : (↑(q B).sites : Set (PDE.Vec d)) ≠ ↑(q C).sites := by
      intro heq
      apply hqne
      cases hqB : q B
      cases hqC : q C
      simp only [hqB, hqC, Finset.coe_inj] at heq
      have he := (hdq B).trans (hdq C).symm
      simp only [hqB, hqC] at he
      cases he
      cases heq
      rfl
    have hrawB := (isRecord_of_activeAfter (hq B)).1
    have hrawC := (isRecord_of_activeAfter (hq C)).1
    rw [hdq B] at hrawB
    rw [hdq C] at hrawC
    have hsep := rawSites_separation hrawB hrawC hsne (hx B) (hx C)
    rw [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr hd)), dist_eq_norm, mul_comm]
    exact (by linarith only [bRad_pos c hd h, hsep] :
      c.bRad h ≤ PDE.vecEuclideanNorm (x B - x C)).trans
        (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _)

/-- The active records entering the first core merge form a locally finite merge input (Section 13). -/
theorem coreInputs_isMergeInput (c : RepairCtx d) (hd : 0 < d) (n : ℕ)
    {u : ℝ} (hu : 2.3 * c.aRad (n + 1 - 5) ≤ u)
    (hmono : Monotone c.aRad) : IsMergeInput u (c.coreInputs (c.activeAfter n) n) := by
  refine ⟨?_, ?_, finite_meeting_of_finite_centers (u := u) ?_ ?_⟩
  · rintro B ⟨q, hq, _, hdate, y, r, hy, rfl⟩
    have hb := isLeastBallOf_bounds (isRecord_of_activeAfter hq) (bRad_pos c hd _) hy
    exact ⟨mul_nonneg (by norm_num) hb.1, (mul_le_mul_of_nonneg_left
      (hb.2.trans (hmono (by omega))) (by norm_num)).trans hu, le_rfl, singleton_nonempty _⟩
  · rintro B ⟨q, hq, _, _, y, r, hy, rfl⟩ C ⟨q', _, _, _, z, s, hz, rfl⟩ hne
    change Disjoint ({Sum.inl q} : Set (Record d ⊕ Label d)) {Sum.inl q'}
    rw [Set.disjoint_singleton_right, Set.mem_singleton_iff]
    intro heq
    have hqq : q' = q := Sum.inl.inj heq
    subst q'
    have he := isLeastBallOf_unique (isRecord_of_activeAfter hq) (bRad_pos c hd _) hy hz
    obtain ⟨hey, her⟩ := Prod.mk.inj he
    exact hne (by rw [hey, her])
  · rintro B ⟨q, hq, _, hdate, y, r, hy, rfl⟩
    have hb := isLeastBallOf_bounds (isRecord_of_activeAfter hq) (bRad_pos c hd _) hy
    exact (mul_le_mul_of_nonneg_left (hb.2.trans (hmono (by omega))) (by norm_num)).trans hu
  · intro M
    refine ((Finset.range (n + 2)).finite_toSet.biUnion fun h _ =>
      finite_coreInputs_centers_date c hd n h M).subset ?_
    rintro B ⟨⟨q, hq, _, hdq, y, r, hy, hB⟩, hM⟩
    exact mem_iUnion₂.mpr ⟨q.date, Finset.mem_range.mpr (by omega), q, hq, rfl, y, r, hy, hB, hM⟩

end IsotropicDrift.Construction
