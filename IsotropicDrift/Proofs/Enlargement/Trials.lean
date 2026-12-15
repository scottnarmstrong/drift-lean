/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Foundations.GeomGram.LeastNorm
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Tactic.Linarith

/-!
# Uniqueness, termination, and containment for trial sequences
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem moveStep_unique {U : Set (LBall d)} {q a b : Vec d × ℝ}
    (ha : MoveStep U q a) (hb : MoveStep U q b) : a = b := by
  obtain ⟨_, _, _, v, hv, _, hminv, ha₁, ha₂⟩ := ha
  obtain ⟨_, _, _, w, hw, _, hminw, hb₁, hb₂⟩ := hb
  have h : v = w := IsotropicDrift.Foundations.eq_of_forall_vecEuclideanNorm_le
    (convex_convexHull ℝ _) hv hw hminv hminw
    |>.symm
  exact Prod.ext (ha₁.trans (h ▸ hb₁.symm)) (ha₂.trans hb₂.symm)

theorem moveStep_existsUnique_of_contact {U : Set (LBall d)} {q : Vec d × ℝ}
    (hn : ¬ eBall q.1 q.2 ⊆ ballsUnion U) (hr : ¬ IsRetainedTrial U q)
    (hfin : (contactBalls U q).Finite)
    (hcenter : ∀ B ∈ contactBalls U q, q.1 ≠ B.center)
    (hpair : ((fun B : LBall d => unitNormal B.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v) :
    ∃! q', MoveStep U q q' := by
  classical
  have hnear : ∃ B ∈ nearBalls U q,
      B.radius - vecEuclideanNorm (q.1 - B.center) < -(varthetaD d * q.2) := by
    by_contra! h
    exact hr ⟨hn, h⟩
  have hcontacts : (contactBalls U q).Nonempty := by
    obtain ⟨B, hB, _⟩ := hnear
    exact ⟨B, hB.1⟩
  let S := (fun B : LBall d => unitNormal B.center q.1) '' contactBalls U q
  obtain ⟨v, ⟨hv, hmin⟩, _⟩ :=
    IsotropicDrift.Foundations.existsUnique_least_norm_convexHull (hfin.image _) (S := S)
      (hcontacts.image _)
  have hu : ∀ u ∈ S, vecEuclideanNorm u = 1 := by
    rintro _ ⟨C, hC, rfl⟩
    exact IsotropicDrift.Foundations.vecEuclideanNorm_radialDir (hcenter C hC)
  have hp := IsotropicDrift.Foundations.inv_sqrt_lt_vecEuclideanNorm_of_mem_convexHull hu hpair hv
  have hnz : v ≠ 0 := by
    intro h
    rw [h, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] at hp
    exact (not_lt_of_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))) hp
  refine ⟨(q.1 - ((mAttach d - 2) * q.2) • ((vecEuclideanNorm v)⁻¹ • v),
      mAttach d * q.2), ⟨hn, hnear, hcenter, v, hv, hnz, hmin, rfl, rfl⟩, ?_⟩
  exact fun _ h => moveStep_unique h ⟨hn, hnear, hcenter, v, hv, hnz, hmin, rfl, rfl⟩

private theorem no_move_of_terminal {U : Set (LBall d)} {q q' : Vec d × ℝ}
    (ht : eBall q.1 q.2 ⊆ ballsUnion U ∨ IsRetainedTrial U q) (hs : MoveStep U q q') :
    False := by
  rcases ht with h | h
  · exact hs.1 h
  · obtain ⟨B, hB, hlt⟩ := hs.2.1
    exact (not_lt_of_ge (h.2 B hB)) hlt

private theorem moveChain_prefix {U : Set (LBall d)} {start q : Vec d × ℝ}
    {k l : ℕ} (h : MoveChain U start l q) (hk : k < l) :
    ∃ a b, MoveChain U start k a ∧ MoveStep U a b := by
  induction h with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | @succ l q q' hc hs ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact ih hlt
    · exact ⟨q, q', hc, hs⟩

private theorem moveChain_unique {U : Set (LBall d)} {start a b : Vec d × ℝ}
    {k : ℕ} (ha : MoveChain U start k a) (hb : MoveChain U start k b) : a = b := by
  induction ha generalizing b with
  | zero => cases hb; rfl
  | succ _ hsa ih =>
    cases hb with
    | succ hb hsb => exact moveStep_unique hsa ((ih hb).symm ▸ hsb)

private theorem terminalTrials_unique {U : Set (LBall d)} {start a q : Vec d × ℝ}
    {l k : ℕ} (ha : MoveChain U start l a)
    (hta : eBall a.1 a.2 ⊆ ballsUnion U ∨ IsRetainedTrial U a) (hq : MoveChain U start k q)
    (ht : eBall q.1 q.2 ⊆ ballsUnion U ∨ IsRetainedTrial U q) :
    a = q := by
  rcases lt_trichotomy l k with hlt | rfl | hgt
  · obtain ⟨b, c, hb, hs⟩ := moveChain_prefix hq hlt
    exact (no_move_of_terminal hta ((moveChain_unique hb ha) ▸ hs)).elim
  · exact moveChain_unique ha hq
  · obtain ⟨b, c, hb, hs⟩ := moveChain_prefix ha hgt
    exact (no_move_of_terminal ht ((moveChain_unique hb hq) ▸ hs)).elim

theorem terminal_existsUnique_of_progress {U : Set (LBall d)} (start : Vec d × ℝ)
    (J : ℕ) (hbound : ∀ k q, MoveChain U start k q → k ≤ J)
    (hprogress : ∀ k q, MoveChain U start k q →
      ¬ eBall q.1 q.2 ⊆ ballsUnion U → ¬ IsRetainedTrial U q → ∃ q', MoveStep U q q') :
    ∃! q : Vec d × ℝ, (∃ k, MoveChain U start k q) ∧
      (eBall q.1 q.2 ⊆ ballsUnion U ∨ IsRetainedTrial U q) := by
  classical
  have hex : ∃ k q, MoveChain U start k q ∧
      (eBall q.1 q.2 ⊆ ballsUnion U ∨ IsRetainedTrial U q) := by
    by_contra! h
    have hchain (k : ℕ) : ∃ q, MoveChain U start k q := by
      induction k with
      | zero => exact ⟨start, MoveChain.zero⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        have hnt := h k q hq
        obtain ⟨q', hs⟩ := hprogress k q hq hnt.1 hnt.2
        exact ⟨q', MoveChain.succ hq hs⟩
    obtain ⟨q, hq⟩ := hchain (J + 1)
    exact (Nat.not_succ_le_self J) (hbound _ _ hq)
  obtain ⟨k, q, hq, ht⟩ := hex
  refine ⟨q, ⟨⟨k, hq⟩, ht⟩, ?_⟩
  rintro a ⟨⟨l, ha⟩, hta⟩
  exact terminalTrials_unique ha hta hq ht

theorem isRebuilt_unique {n : ℕ} {U : Set (LBall d)} {B Q Q' : LBall d}
    (hQ : IsRebuilt n U B Q) (hQ' : IsRebuilt n U B Q') : Q = Q' := by
  obtain ⟨hl, _, ⟨k, hk⟩, hr⟩ := hQ
  obtain ⟨hl', _, ⟨l, hlc⟩, hr'⟩ := hQ'
  have he := terminalTrials_unique hk (Or.inr hr) hlc (Or.inr hr')
  cases Q
  cases Q'
  simp only [Prod.mk.injEq] at he
  obtain ⟨hx, hrad⟩ := he
  cases hx
  cases hrad
  exact LBall.mk.injEq .. |>.mpr ⟨hl.trans hl'.symm, rfl, rfl⟩

theorem muStage_nonneg (d n : ℕ) : 0 ≤ muStage d n := by
  unfold muStage
  positivity

theorem muStage_le_one (d n : ℕ) : muStage d n ≤ 1 := by
  by_cases hd : d = 0
  · subst d
    simp [muStage, zero_pow (by omega : n + 10 ≠ 0)]
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
  linarith only [hd']

private theorem move_multiplier_nonneg (d : ℕ) : 0 ≤ mAttach d - 2 := by
  unfold mAttach
  rw [add_sub_cancel_right]
  positivity

private theorem moveStep_geom {U : Set (LBall d)} {q q' : Vec d × ℝ}
    (hs : MoveStep U q q') (hq : 0 ≤ q.2) :
    vecEuclideanNorm (q'.1 - q.1) = (mAttach d - 2) * q.2 ∧ q'.2 = mAttach d * q.2 := by
  obtain ⟨_, _, _, v, _, hvne, _, hx, hr⟩ := hs
  have hv : 0 < vecEuclideanNorm v := PDE.vecEuclideanNorm_pos_iff.mpr hvne
  have hu : vecEuclideanNorm ((vecEuclideanNorm v)⁻¹ • v) = 1 := by
    rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  refine ⟨?_, hr⟩
  rw [hx, sub_sub_cancel_left, vecEuclideanNorm_neg, vecEuclideanNorm_smul,
    abs_of_nonneg (mul_nonneg (move_multiplier_nonneg d) hq), hu, mul_one]

theorem moveChain_radius_displacement {U : Set (LBall d)} {start q : Vec d × ℝ}
    {k : ℕ} (h : MoveChain U start k q) (hstart : 0 ≤ start.2) :
    q.2 = mAttach d ^ k * start.2 ∧ start.2 ≤ q.2 ∧
      vecEuclideanNorm (q.1 - start.1) + start.2 ≤ q.2 := by
  induction h with
  | zero =>
    rw [pow_zero, one_mul, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact ⟨rfl, le_rfl, le_rfl⟩
  | @succ k q q' _ hs ih =>
    obtain ⟨hk, hle, hd⟩ := ih
    have hq : 0 ≤ q.2 := hstart.trans hle
    obtain ⟨hmove, hr⟩ := moveStep_geom hs hq
    have hdelta : (mAttach d - 2) * q.2 + q.2 ≤ q'.2 := by
      rw [hr, sub_mul]
      linarith only [hq]
    have hinc : q.2 ≤ q'.2 := (le_add_of_nonneg_left
      (mul_nonneg (move_multiplier_nonneg d) hq)).trans hdelta
    refine ⟨?_, hle.trans hinc, ?_⟩
    · rw [hr, hk, pow_succ', mul_assoc]
    calc
      vecEuclideanNorm (q'.1 - start.1) + start.2
          ≤ vecEuclideanNorm (q'.1 - q.1) + vecEuclideanNorm (q.1 - start.1) + start.2 := by
            apply add_le_add_left
            simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (q'.1 - q.1) (q.1 - start.1)
      _ ≤ q'.2 := by rw [hmove, add_assoc]; exact (add_le_add_right hd _).trans hdelta

theorem moveChain_ball_subset {U : Set (LBall d)} {start q : Vec d × ℝ}
    {k : ℕ} (h : MoveChain U start k q) (hstart : 0 ≤ start.2) :
    eBall start.1 start.2 ⊆ eBall q.1 q.2 := by
  intro x hx
  change vecEuclideanNorm (x - start.1) < start.2 at hx
  change vecEuclideanNorm (x - q.1) < q.2
  have htri := vecEuclideanNorm_add_le (x - start.1) (start.1 - q.1)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm start.1 q.1] at htri
  have hdist := (moveChain_radius_displacement h hstart).2.2
  exact htri.trans_lt ((add_lt_add_left hx _).trans_le (by
    rwa [add_comm]))

end IsotropicDrift.Construction

end
