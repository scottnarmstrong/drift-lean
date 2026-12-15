/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.Scales
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Localization of truncated quotient distance

Stop a path at its first crossing of the sphere. The paid-length
bound rules out such a crossing for any path below the truncation.
-/

public section

open PDE Set
open scoped ENNReal Classical

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_self (x : Vec d) : vecEuclideanNorm (x - x) = 0 := by
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

private theorem exists_sphere_crossing {a b x : Vec d} {r : ℝ}
    (ha : vecEuclideanNorm (a - x) < r) (hb : r ≤ vecEuclideanNorm (b - x)) :
    ∃ w ∈ segment ℝ a b, vecEuclideanNorm (w - x) = r ∧
      vecEuclideanNorm (a - w) + vecEuclideanNorm (w - b) = vecEuclideanNorm (a - b) := by
  let l : ℝ → Vec d := fun t => a + t • (b - a)
  let f : ℝ → ℝ := fun t => vecEuclideanNorm (l t - x)
  have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous f := continuous_vecEuclideanNorm.comp (hl.sub continuous_const)
  have h0 : f 0 = vecEuclideanNorm (a - x) := by simp [f, l]
  have h1 : f 1 = vecEuclideanNorm (b - x) := by simp [f, l]
  have hR : r ∈ Icc (f 0) (f 1) := ⟨h0 ▸ ha.le, h1 ▸ hb⟩
  obtain ⟨t, ht, htf⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hR
  have hleft : a - l t = t • (a - b) := by simp [l, smul_sub]
  have hright : l t - b = (1 - t) • (a - b) := by simp [l, sub_smul, smul_sub]; abel
  refine ⟨l t, ?_, htf, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  rw [hleft, hright, vecEuclideanNorm_smul, vecEuclideanNorm_smul,
    abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

private theorem closedEBall_convex (x : Vec d) (r : ℝ) : Convex ℝ (closedEBall x r) := by
  by_cases hr : 0 ≤ r
  · have h : closedEBall x r = euclideanClosedBall x r := by
      ext z
      exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
    rw [h]
    exact convex_euclideanClosedBall _ _
  · have he : closedEBall x r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hr ((vecEuclideanNorm_nonneg (z - x)).trans hz)
    rw [he]
    exact convex_empty

private noncomputable def stepCost (F : Set (Vec d × ℝ)) (x y : Vec d) : ℝ :=
  if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
  else vecEuclideanNorm (y - x)

private theorem paid_cons (F : Set (Vec d × ℝ)) (a b : Vec d) (P : List (Vec d)) :
    paidLength F (a :: b :: P) = stepCost F a b + paidLength F (b :: P) :=
  paidLength_cons_cons F a b P

private theorem stepCost_le_of_segment (F : Set (Vec d × ℝ)) {a b z : Vec d}
    (hz : z ∈ segment ℝ a b)
    (hn : vecEuclideanNorm (a - z) + vecEuclideanNorm (z - b) = vecEuclideanNorm (a - b)) :
    stepCost F a z ≤ stepCost F a b := by
  unfold stepCost
  by_cases h : ∃ B ∈ F, a ∈ closedEBall B.1 B.2 ∧ b ∈ closedEBall B.1 B.2
  · obtain ⟨B, hB, ha, hb⟩ := h
    have hz' := (closedEBall_convex B.1 B.2).segment_subset ha hb hz
    rw [ite_eq_left ⟨B, hB, ha, hz'⟩, ite_eq_left ⟨B, hB, ha, hb⟩]
  · rw [ite_eq_right h]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · rw [vecEuclideanNorm_sub_comm z a, vecEuclideanNorm_sub_comm b a, ← hn]
      exact le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)

private theorem path_inside_or_stop (F : Set (Vec d × ℝ)) (x : Vec d) (r : ℝ)
    {a y : Vec d} {P : List (Vec d)} (hP : IsPolygonPath a y P)
    (ha : vecEuclideanNorm (a - x) < r) :
    (∀ b ∈ P, b ∈ closedEBall x r) ∨
      ∃ z Q, IsPolygonPath a z Q ∧ (∀ w ∈ Q, w ∈ closedEBall x r) ∧
        vecEuclideanNorm (z - x) = r ∧ paidLength F Q ≤ paidLength F P := by
  induction P generalizing a with
  | nil => cases hP.1
  | cons b P ih =>
    have heb : b = a := Option.some.inj hP.1
    subst b
    cases P with
    | nil =>
      left
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact ha.le
    | cons b P =>
      have htail : IsPolygonPath b y (b :: P) :=
        ⟨rfl, by simpa only [List.getLast?_cons_cons] using hP.2⟩
      by_cases hb : vecEuclideanNorm (b - x) < r
      · rcases ih htail hb with ht | ⟨z, Q, hQ, hW, hz, hc⟩
        · left
          intro c hc
          rcases List.mem_cons.mp hc with he | hc
          · exact he ▸ ha.le
          · exact ht c hc
        · right
          cases Q with
          | nil => cases hQ.1
          | cons c Q =>
            have hcb : c = b := Option.some.inj hQ.1
            subst c
            refine ⟨z, a :: b :: Q, ⟨rfl, ?_⟩, ?_, hz, ?_⟩
            · simpa only [List.getLast?_cons_cons] using hQ.2
            · intro c hc'
              rcases List.mem_cons.mp hc' with he | hc'
              · exact he ▸ ha.le
              · exact hW c hc'
            · rw [paid_cons, paid_cons F a b P]
              exact add_le_add le_rfl hc
      · obtain ⟨z, hseg, hz, hnorm⟩ := exists_sphere_crossing ha (le_of_not_gt hb)
        right
        refine ⟨z, [a, z], ⟨rfl, rfl⟩, ?_, hz, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
          exact hc.elim (fun he => he ▸ ha.le) (fun he => he ▸ hz.le)
        · rw [paid_cons, paid_cons F a b P]
          exact add_le_add (stepCost_le_of_segment F hseg hnorm) (paidLength_nonneg F _)

private theorem local_step_eq {F F' : Set (Vec d × ℝ)} {W : Set (Vec d)}
    (h : {B ∈ F | (closedEBall B.1 B.2 ∩ W).Nonempty} =
      {B ∈ F' | (closedEBall B.1 B.2 ∩ W).Nonempty})
    {a b : Vec d} (ha : a ∈ W) :
    stepCost F a b = stepCost F' a b := by
  have transfer {T T' : Set (Vec d × ℝ)}
      (hT : {B ∈ T | (closedEBall B.1 B.2 ∩ W).Nonempty} ⊆
        {B ∈ T' | (closedEBall B.1 B.2 ∩ W).Nonempty}) :
      (∃ B ∈ T, a ∈ closedEBall B.1 B.2 ∧ b ∈ closedEBall B.1 B.2) →
        ∃ B ∈ T', a ∈ closedEBall B.1 B.2 ∧ b ∈ closedEBall B.1 B.2 := by
    rintro ⟨B, hB, haB, hbB⟩
    exact ⟨B, (hT ⟨hB, a, haB, ha⟩).1, haB, hbB⟩
  simp only [stepCost, propext ⟨transfer h.le, transfer h.symm.le⟩]

private theorem local_paid_eq {F F' : Set (Vec d × ℝ)} {W : Set (Vec d)}
    (h : {B ∈ F | (closedEBall B.1 B.2 ∩ W).Nonempty} =
      {B ∈ F' | (closedEBall B.1 B.2 ∩ W).Nonempty})
    (P : List (Vec d)) (hP : ∀ a ∈ P, a ∈ W) :
    paidLength F P = paidLength F' P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases P with
    | nil => rfl
    | cons b P =>
      rw [paid_cons, paid_cons F' a b P, local_step_eq h (hP a List.mem_cons_self),
        ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))]

private theorem meetingRadius_eq_of_local {F F' : Set (Vec d × ℝ)} {W : Set (Vec d)}
    (h : {B ∈ F | (closedEBall B.1 B.2 ∩ W).Nonempty} =
      {B ∈ F' | (closedEBall B.1 B.2 ∩ W).Nonempty}) :
    meetingRadius F W = meetingRadius F' W := by
  have he (T : Set (Vec d × ℝ)) :
      meetingRadius T W = ⨆ B : {B ∈ T | (closedEBall B.1 B.2 ∩ W).Nonempty},
        ENNReal.ofReal B.val.2 := by
    unfold meetingRadius
    exact le_antisymm
      (iSup_le fun B => iSup_le fun hB => iSup_le fun hW => le_iSup_of_le ⟨B, hB, hW⟩ le_rfl)
      (iSup_le fun B => le_iSup_of_le B.val (le_iSup_of_le B.property.1
        (le_iSup_of_le B.property.2 le_rfl)))
  rw [he, he, h]

private theorem truncation_le_of_paths (F : Set (Vec d × ℝ)) (G : Set (Vec d))
    (x : Vec d) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ y ∈ G, ∀ P, IsPolygonPath x y P → a ≤ ENNReal.ofReal (paidLength F P)) :
    a ≤ quotientDistSet F G x := by
  refine le_iInf₂ fun y hy => ?_
  rw [← ENNReal.ofReal_toReal ha]
  apply ENNReal.ofReal_le_ofReal
  apply le_quotientDistBalls F
  intro P hP
  exact ENNReal.toReal_le_of_le_ofReal (paidLength_nonneg F P) (h y hy P hP)

private theorem truncation_le_of_local {F F' : Set (Vec d × ℝ)} {G G' : Set (Vec d)}
    {x : Vec d} {s : ℝ} (hs : 0 < s)
    (hF : {B ∈ F | (closedEBall B.1 B.2 ∩ closedEBall x (2 * s)).Nonempty} =
      {B ∈ F' | (closedEBall B.1 B.2 ∩ closedEBall x (2 * s)).Nonempty})
    (hG : G ∩ closedEBall x (2 * s) = G' ∩ closedEBall x (2 * s))
    (hboundary : ∀ z P, IsPolygonPath x z P →
      (∀ a ∈ P, a ∈ closedEBall x (2 * s)) → vecEuclideanNorm (z - x) = 2 * s →
      s ≤ paidLength F P) :
    min (quotientDistSet F' G' x) (ENNReal.ofReal s) ≤
      min (quotientDistSet F G x) (ENNReal.ofReal s) := by
  refine le_min (truncation_le_of_paths F G x
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) ?_) (min_le_right _ _)
  intro y hy P hP
  rcases path_inside_or_stop F x (2 * s) hP (by rw [norm_sub_self]; positivity) with
    hinside | ⟨z, Q, hQ, hW, hz, hp⟩
  · have hyP : y ∈ P := List.mem_of_getLast? hP.2
    have hy' : y ∈ G' ∩ closedEBall x (2 * s) := hG ▸ ⟨hy, hinside y hyP⟩
    refine (min_le_left _ _).trans ((iInf₂_le y hy'.1).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [local_paid_eq hF P hinside]
    exact quotientDistBalls_le_paidLength F' hP
  · exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ((hboundary z Q hQ hW hz).trans hp))

/-- **`l.quotient`(c)**, dependence (Section 7 of an earlier version). -/
theorem quotientDist_truncation_local (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H H' : Set (Label d)),
      IsAdmissibleHierarchy S n H → IsAdmissibleHierarchy S n H' →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L L' : Set (LBall d),
      IsRescaledList H A L → IsRescaledList H' A L' →
      ∀ σ' : ℝ, 0 < σ' → ∀ x : PDE.Vec d,
      meetingRadius (ballsOfList L) (closedEBall x (2 * σ')) ≤ ENNReal.ofReal (σ' / 10) →
      {B ∈ ballsOfList L | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ')).Nonempty} =
        {B ∈ ballsOfList L' | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ')).Nonempty} →
      ∀ G G' : Set (PDE.Vec d), IsClosed G → G.Nonempty → IsClosed G' → G'.Nonempty →
      G ∩ closedEBall x (2 * σ') = G' ∩ closedEBall x (2 * σ') →
      min (quotientDistSet (ballsOfList L) G x) (ENNReal.ofReal σ') =
        min (quotientDistSet (ballsOfList L') G' x) (ENNReal.ofReal σ') := by
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hsep
  refine ⟨N, ?_⟩
  intro S hS n H H' hH hH' A hA hAmax L L' hL hL' s hs x hr hballs G G' _ _ _ _ hG
  have hboundary (J : Set (Label d)) (hJ : IsAdmissibleHierarchy S n J)
      (U : Set (LBall d)) (hU : IsRescaledList J A U)
      (hR : meetingRadius (ballsOfList U) (closedEBall x (2 * s)) ≤ ENNReal.ofReal (s / 10))
      (z : Vec d) (P : List (Vec d)) (hP : IsPolygonPath x z P)
      (hW : ∀ a ∈ P, a ∈ closedEBall x (2 * s)) (hz : vecEuclideanNorm (z - x) = 2 * s) :
      s ≤ paidLength (ballsOfList U) P := by
    have hnorm : vecEuclideanNorm (x - z) = 2 * s := (vecEuclideanNorm_sub_comm x z).trans hz
    have hmul : 10 * meetingRadius (ballsOfList U) (closedEBall x (2 * s)) ≤
        ENNReal.ofReal (vecEuclideanNorm (x - z)) := by
      rw [hnorm]
      refine (mul_le_mul' le_rfl hR).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hs])
    have h := (hN S hS n J hJ A hA hAmax U hU _ x z P hP hW).1 hmul
    linarith only [h, hnorm, hs]
  have hr' : meetingRadius (ballsOfList L') (closedEBall x (2 * s)) ≤ ENNReal.ofReal (s / 10) :=
    (meetingRadius_eq_of_local hballs).symm.trans_le hr
  exact le_antisymm
    (truncation_le_of_local hs hballs.symm hG.symm (hboundary H' hH' L' hL' hr'))
    (truncation_le_of_local hs hballs hG (hboundary H hH L hL hr))

end IsotropicDrift.Construction

end
