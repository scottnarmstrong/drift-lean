/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-!
# Locality of a single orthogonal insertion
-/

public section

open Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem isOpen_eBall (z : PDE.Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem isOpen_ballsUnion (Bs : Set (LBall d)) : IsOpen (ballsUnion Bs) :=
  isOpen_iUnion fun B => isOpen_iUnion fun _ => isOpen_eBall B.center B.radius

theorem mem_ballsUnion {x : PDE.Vec d} {Bs : Set (LBall d)} :
    x ∈ ballsUnion Bs ↔ ∃ B ∈ Bs, x ∈ B.ball := by
  simp only [ballsUnion, mem_iUnion, exists_prop]

private theorem frontier_agree {W U V : Set (PDE.Vec d)} (hW : IsOpen W)
    (h : W ∩ U = W ∩ V) {q : PDE.Vec d} (hq : q ∈ W)
    (hU : IsOpen U) (hV : IsOpen V) : q ∈ frontier U ↔ q ∈ frontier V := by
  rw [frontier, frontier, hU.interior_eq, hV.interior_eq]
  have hclosure : q ∈ closure U ↔ q ∈ closure V := by
    have hu : W ∩ closure U ⊆ closure (W ∩ U) := hW.inter_closure
    have hv : W ∩ closure V ⊆ closure (W ∩ V) := hW.inter_closure
    exact ⟨fun hqU => closure_mono inter_subset_right (h ▸ hu ⟨hq, hqU⟩),
      fun hqV => closure_mono inter_subset_right (h.symm ▸ hv ⟨hq, hqV⟩)⟩
  exact and_congr hclosure
    (not_congr ⟨fun hu => (show q ∈ W ∩ V from h ▸ ⟨hq, hu⟩).2,
      fun hv => (show q ∈ W ∩ U from h.symm ▸ ⟨hq, hv⟩).2⟩)

private theorem union_agree_of_ballsMeeting_eq {W : Set (PDE.Vec d)} {U V : Set (LBall d)}
    (h : ballsMeeting W U = ballsMeeting W V) :
    W ∩ ballsUnion U = W ∩ ballsUnion V := by
  have imp : ∀ {U V : Set (LBall d)}, ballsMeeting W U = ballsMeeting W V →
      W ∩ ballsUnion U ⊆ W ∩ ballsUnion V := by
    intro U V huv x hx
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx.2
    have hBu : B ∈ ballsMeeting W U := ⟨hB, x, hxB, hx.1⟩
    have hBv : B ∈ ballsMeeting W V := huv ▸ hBu
    exact ⟨hx.1, mem_ballsUnion.mpr ⟨B, hBv.1, hxB⟩⟩
  exact Subset.antisymm (imp h) (imp h.symm)

private theorem parents_meet_window {W : Set (PDE.Vec d)} (hW : IsOpen W)
    {U : Set (LBall d)} {q : PDE.Vec d} {J : Finset (LBall d)}
    (hq : q ∈ W) (hp : q ∈ sphereStratum (ballsUnion U) J)
    (hJ : (↑J : Set (LBall d)) ⊆ U) : (↑J : Set (LBall d)) ⊆ ballsMeeting W U := by
  intro B hB
  have hfrontier : q ∈ frontier B.ball := mem_iInter₂.mp hp.2 B hB
  have hhit := (mem_closure_iff.mp (frontier_subset_closure hfrontier)) W hW hq
  exact ⟨hJ hB, inter_comm W B.ball ▸ hhit⟩

theorem insertionOutcome_imp_of_ballsMeeting_eq
    (hd : 3 ≤ d) {c : LBall d} (hc : 0 < c.radius) {t : ℝ} (ht : t ≤ 2.50)
    {U V : Set (LBall d)} {Q : Retained d}
    (h : ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius)) U =
         ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius)) V)
    (hQ : IsInsertionOutcome t U c Q) : IsInsertionOutcome t V c Q := by
  let W := eBall c.center (2 * 12 ^ d * c.radius)
  have hW : IsOpen W := isOpen_eBall _ _
  have hUV := union_agree_of_ballsMeeting_eq h
  have inside {x : PDE.Vec d} (hx : x ∈ W) : x ∈ ballsUnion U ↔ x ∈ ballsUnion V :=
    ⟨fun hu => (show x ∈ W ∩ ballsUnion V from hUV ▸ ⟨hx, hu⟩).2,
      fun hv => (show x ∈ W ∩ ballsUnion U from hUV.symm ▸ ⟨hx, hv⟩).2⟩
  have strata {x : PDE.Vec d} {J : Finset (LBall d)} (hx : x ∈ W) :
      x ∈ sphereStratum (ballsUnion U) J ↔ x ∈ sphereStratum (ballsUnion V) J :=
    and_congr (frontier_agree hW hUV hx (isOpen_ballsUnion U) (isOpen_ballsUnion V)) Iff.rfl
  have hp : (12 : ℝ) ^ 3 ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hw6 : 6 ≤ (2 : ℝ) * 12 ^ d := by linarith only [hp, show (12 : ℝ) ^ 3 = 1728 by norm_num]
  have hw12 : (12 : ℝ) ^ d ≤ 2 * 12 ^ d :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  have near_mem {x : PDE.Vec d} (hx : PDE.vecEuclideanNorm (c.center - x) < 6 * c.radius) :
      x ∈ W := by
    change PDE.vecEuclideanNorm (x - c.center) < _
    rw [PDE.vecEuclideanNorm_sub_comm x]
    exact hx.trans_le (mul_le_mul_of_nonneg_right hw6 hc.le)
  have stratum_mem {x : PDE.Vec d} {m : ℕ} (hm : m ≤ d)
      (hx : PDE.vecEuclideanNorm (x - c.center) < 12 ^ m * c.radius) : x ∈ W :=
    hx.trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num) hm).trans hw12) hc.le)
  have admissible {J : Finset (LBall d)} :
      IsAdmissibleStratum U c.center c.radius J ↔ IsAdmissibleStratum V c.center c.radius J := by
    constructor
    · rintro ⟨hm, hJ, q, hq, hdq⟩
      have hqw := stratum_mem hm hdq
      have hJU := parents_meet_window hW hqw hq hJ
      exact ⟨hm, fun B hB => (show B ∈ ballsMeeting W V from h ▸ hJU hB).1,
        q, (strata hqw).mp hq, hdq⟩
    · rintro ⟨hm, hJ, q, hq, hdq⟩
      have hqw := stratum_mem hm hdq
      have hJV := parents_meet_window hW hqw hq hJ
      exact ⟨hm, fun B hB => (show B ∈ ballsMeeting W U from h.symm ▸ hJV hB).1,
        q, (strata hqw).mpr hq, hdq⟩
  refine ⟨hQ.1, ?_, ?_⟩
  · intro hsub
    apply hQ.2.1
    intro x hx
    have htx : t ≤ 2 * 12 ^ d := ht.trans ((by norm_num : (2.50 : ℝ) ≤ 6).trans hw6)
    have hxW : x ∈ W := (show PDE.vecEuclideanNorm (x - c.center) < t * c.radius from hx).trans_le
      (mul_le_mul_of_nonneg_right htx hc.le)
    exact (inside hxW).mpr (hsub hx)
  · rcases hQ.2.2 with ⟨hfar, hroot⟩ | ⟨⟨y, hy, hdy⟩, hJ, hmax, hpS, hmin, hr⟩
    · exact Or.inl ⟨fun y hy => le_of_not_gt fun hdy =>
        (not_lt_of_ge (hfar y ((inside (near_mem hdy)).mpr hy))) hdy, hroot⟩
    · have hJ' := hJ
      obtain ⟨hm, _, q, hq, hdq⟩ := hJ'
      have hclose := (hmin q hq).trans_lt hdq
      refine Or.inr ⟨⟨y, (inside (near_mem hdy)).mp hy, hdy⟩, admissible.mp hJ,
        fun J hJ' => hmax J (admissible.mpr hJ'), (strata (stratum_mem hm hclose)).mp hpS, ?_, hr⟩
      intro x hx
      by_contra! hlt
      exact (not_lt_of_ge (hmin x ((strata (stratum_mem hm (hlt.trans hclose))).mpr hx))) hlt

/-- Proof fact of `p.fixed`(f) (Section 7; used at Section 7, Section 13): the decision for a member
`(z, ρ)` depends only on the retained higher balls meeting `B_{2·12^d ρ}(z)`. -/
theorem fixed_decision_reach (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S n _ A L t => ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
      IsAdmissibleHierarchy S n H' → IsRescaledList H' A L' → ∀ c ∈ L, c ∈ L' →
      ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
          (higherRetained t L c.label.generation) =
        ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
          (higherRetained t L' c.label.generation) →
      {Q ∈ retained t L | Q.ball.label = c.label} =
        {Q ∈ retained t L' | Q.ball.label = c.label} := by
  apply forHierarchyScales_of_forall
  intro K α S n H hH A _ _ L hL t _ ht' H' L' hH' hL' c hc hc' h
  have source : ∀ {H : Set (Label d)} {L : Set (LBall d)},
      IsAdmissibleHierarchy S n H → IsRescaledList H A L → c ∈ L → ∀ Q : Retained d,
      Q ∈ {Q ∈ retained t L | Q.ball.label = c.label} ↔
        IsInsertionOutcome t (higherRetained t L c.label.generation) c Q := by
    intro H L hH hL hc Q
    constructor
    · rintro ⟨hQ, hl⟩
      obtain ⟨b, hb, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
      have heq := hL.1 hb hc (ho.1.symm.trans hl)
      exact heq ▸ ho
    · exact fun ho => ⟨(mem_retained_iff t L n (list_generation_le hH hL) Q).mpr
        ⟨c, hc, ho⟩, ho.1⟩
  ext Q
  rw [source hH hL hc Q, source hH' hL' hc' Q]
  exact ⟨insertionOutcome_imp_of_ballsMeeting_eq hd (list_radius_pos hH hL hc) ht' h,
    insertionOutcome_imp_of_ballsMeeting_eq hd (list_radius_pos hH' hL' hc') ht' h.symm⟩

end IsotropicDrift.Construction
