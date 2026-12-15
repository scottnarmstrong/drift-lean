/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Excess.RecordSurvival
import IsotropicDrift.Proofs.Merge.Enclosing

/-! # Geometry of the previous continuing regions in Section 12 -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem activeAfter_date_le (c : RepairCtx d) {q : Record d} {n : ℕ}
    (hq : q ∈ c.activeAfter n) : q.date ≤ n := by
  induction n with
  | zero => exact (show q.date = 0 from hq.1).le
  | succ n ih =>
    rw [RepairCtx.activeAfter] at hq
    rcases hq with hq | hq
    · exact (show q.date = n + 1 from hq.1).le
    · exact (ih hq.1).trans (Nat.le_succ n)

private theorem activeAfter_of_stays (c : RepairCtx d) {q : Record d} {n : ℕ}
    (hq : q ∈ c.stays n) : q ∈ c.activeAfter (n + 1) := by
  rw [RepairCtx.activeAfter]
  exact Or.inr hq

private theorem center_mem_eBall' (z : Vec d) {r : ℝ} (hr : 0 < r) : z ∈ eBall z r := by
  change vecEuclideanNorm (z - z) < r
  rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

private theorem radius_le_of_eBall_subset_closedEBall (hd : 0 < d)
    {x y : Vec d} {b r : ℝ} (hb : 0 < b) (h : eBall x b ⊆ closedEBall y r) : b ≤ r := by
  by_contra! hbr
  have hr : 0 ≤ r := (vecEuclideanNorm_nonneg _).trans (h (center_mem_eBall' x hb))
  let a := (r + b) / 2
  have ha : 0 < a := by dsimp [a]; linarith only [hb, hr]
  have har : r < a := by dsimp [a]; linarith only [hbr]
  have hab : a < b := by dsimp [a]; linarith only [hbr]
  let i : Fin d := ⟨0, hd⟩
  let v : Vec d := Pi.single i a
  have hv : vecEuclideanNorm v = a := by
    rw [vecEuclideanNorm, vecNormSq_eq_sum_sq]
    simp only [v, Pi.single_apply, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.sqrt_sq ha.le]
  have hpos : x + v ∈ eBall x b := by
    change vecEuclideanNorm (x + v - x) < b
    simpa only [add_sub_cancel_left, hv] using hab
  have hneg : x - v ∈ eBall x b := by
    change vecEuclideanNorm (x - v - x) < b
    rw [show x - v - x = -v by abel, vecEuclideanNorm_neg, hv]
    exact hab
  have hdiam := norm_sub_triangle (x + v) y (x - v)
  have heq : x + v - (x - v) = (2 : ℝ) • v := by rw [two_smul]; abel
  rw [heq, vecEuclideanNorm_smul, hv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    vecEuclideanNorm_sub_comm y (x - v)] at hdiam
  have hR : 2 * a ≤ r + r := hdiam.trans (add_le_add (h hpos) (h hneg))
  linarith only [har, hR]

private theorem bRad_le_of_isLeastBall (c : RepairCtx d) (hd : 0 < d)
    {n : ℕ} {q : Record d} (hq : q ∈ c.activeAfter n) {y : Vec d} {r : ℝ}
    (hb : 0 < c.bRad q.date) (hball : c.IsLeastBallOf q y r) : c.bRad q.date ≤ r := by
  have hrec : c.IsRecord q := by
    induction n with
    | zero => exact hq.2
    | succ n ih =>
      rw [RepairCtx.activeAfter] at hq
      rcases hq with hq | hq
      · exact hq.2
      · exact ih hq.1
  obtain ⟨x, _, hs⟩ := hrec.1
  have hsite : x ∈ (q.sites : Set (Vec d)) := hs.symm ▸ Relation.ReflTransGen.refl
  refine radius_le_of_eBall_subset_closedEBall hd (x := x) hb fun z hz => hball.1 ?_
  exact mem_iUnion₂.mpr ⟨x, hsite, hz⟩

private theorem region_eBall_subset_larger {D : Set (Hole d)} {y : Vec d} {r R M : ℝ}
    (hM : 0 ≤ M) (hmargin : r + 2.86 * M ≤ R)
    (hroot : ∀ h ∈ D, h.rootRadius ≤ M ∧
      h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius)) :
    region D (eBall y r) ⊆ eBall y R := by
  intro u hu
  rcases hu with hu | hu
  · have hu' : vecEuclideanNorm (u - y) < r := hu
    exact hu'.trans_le (le_trans (le_add_of_nonneg_right (by positivity)) hmargin)
  obtain ⟨h, hh, hu⟩ := mem_iUnion₂.mp hu
  obtain ⟨hint, hu⟩ := mem_iUnion.mp hu
  obtain ⟨v, hv, hvy⟩ := hint
  have hx : vecEuclideanNorm (u - h.rootCenter) < 1.01 * h.rootRadius := (hroot h hh).2 hu
  have hv' : vecEuclideanNorm (v - h.rootCenter) < 1.85 * h.rootRadius := hv
  have hy : vecEuclideanNorm (v - y) < r := hvy
  have huv := norm_sub_triangle u h.rootCenter v
  have huy := norm_sub_triangle u v y
  rw [vecEuclideanNorm_sub_comm h.rootCenter v] at huv
  have hm := (hroot h hh).1
  change vecEuclideanNorm (u - y) < R
  linarith only [hx, hv', hy, huv, huy, hm, hmargin]

/-- At step `n → n + 1`, a continuing region of date at least `n - 1` from the preceding
output lies inside a continuing base with the same owner. The room inequality is the
radius estimate from Section 12 for the preceding holes. -/
theorem exists_continuing_base_superset_of_previous (c : RepairCtx d) (hd : 0 < d) (m : ℕ)
    {e : PendingEntry d} (he : e ∈ c.continuing m) (hdate : m ≤ e.owner.date)
    {M : ℝ} (hM : 0 ≤ M) (hroom : 2.86 * M ≤ 0.01 * c.bRad m) (hb : 0 < c.bRad m)
    (hroot : ∀ h ∈ c.holes (m + 1), h.rootRadius ≤ M ∧
      h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius)) :
    ∃ e' ∈ c.continuing (m + 1), e'.kind = PendingKind.cont ∧ e'.owner = e.owner ∧
      region (c.holes (m + 1)) (eBall e.baseCenter e.baseRadius) ⊆ eBall e'.baseCenter e'.baseRadius := by
  obtain ⟨q, hq, y, r, hball, rfl⟩ := he
  change m ≤ q.date at hdate
  have hqm : q.date = m := le_antisymm (activeAfter_date_le c hq.1) hdate
  have hb' : 0 < c.bRad q.date := hqm ▸ hb
  have hr := bRad_le_of_isLeastBall c hd hq.1 hb' hball
  rw [hqm] at hr
  have hstay := activeAfter_of_stays c hq
  let e' : PendingEntry d :=
    ⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r⟩
  refine ⟨e', mem_continuing_of_recent_record c hstay (by omega) hball, rfl, rfl, ?_⟩
  refine region_eBall_subset_larger hM ?_ hroot
  dsimp only [e']
  push_cast
  ring_nf
  linarith only [hroom, mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 0.01)]

end IsotropicDrift.Construction

end
