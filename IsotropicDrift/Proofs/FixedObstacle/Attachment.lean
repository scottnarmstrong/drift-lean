/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.UniqueBirth
import IsotropicDrift.Foundations.GeomGram.SumDirection
import Mathlib.Tactic.Linarith

/-!
# Attachment witnesses for the retained balls
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

private theorem parent_lens (hd : 0 < d) {B : LBall d} (hb : 0 < B.radius)
    {p u : Vec d} {R : ℝ} (hR : 0 < R) (hu : vecEuclideanNorm u = 1)
    (hp : vecEuclideanNorm (p - B.center) = B.radius) (hscale : R * Real.sqrt d ≤ B.radius)
    (hdir : (99 / 100) / Real.sqrt d ≤ vecDot (radialDir B.center p) u) :
    eBall (p - (1 / 2 * R) • u) (R / (7 * Real.sqrt d)) ⊆ B.ball := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs₁ : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd₁
  have hs : 0 < Real.sqrt d := zero_lt_one.trans_le hs₁
  let r := R / (7 * Real.sqrt d)
  let D := vecDot (radialDir B.center p) u
  have hr : 0 < r := by unfold r; positivity
  have hbr : 0 ≤ B.radius - r := by
    have hrR : r ≤ R := div_le_self hR.le (by linarith only [hs₁])
    have hRb := (le_mul_of_one_le_right hR.le hs₁).trans hscale
    linarith only [hrR, hRb]
  have hhalf : R / (2 * Real.sqrt d) ≤ R * D - 2 * r := by
    have hmul := mul_le_mul_of_nonneg_left hdir hR.le
    change R * ((99 / 100) / Real.sqrt d) ≤ R * D at hmul
    have hpos : 0 ≤ R / Real.sqrt d := (div_pos hR hs).le
    have h₁ : R / (2 * Real.sqrt d) = (1 / 2) * (R / Real.sqrt d) := by ring
    have h₂ : r = (1 / 7) * (R / Real.sqrt d) := by unfold r; ring
    have h₃ : R * ((99 / 100) / Real.sqrt d) = (99 / 100) * (R / Real.sqrt d) := by ring
    rw [h₃] at hmul
    linarith only [h₁, h₂, hmul, hpos]
  have hprod : R ^ 2 / 2 ≤ B.radius * (R * D - 2 * r) := by
    have h₁ := mul_le_mul_of_nonneg_left hhalf hb.le
    have h₂ : R ≤ B.radius / Real.sqrt d := (le_div_iff₀ hs).mpr hscale
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ R / 2 by positivity)
    have h₄ : B.radius * (R / (2 * Real.sqrt d)) = R / 2 * (B.radius / Real.sqrt d) := by ring
    linarith only [h₁, h₃, h₄]
  let e : Vec d := (-(1 / 2 * R)) • u
  have heNorm : vecEuclideanNorm e = R / 2 := by
    change vecEuclideanNorm ((-(1 / 2 * R)) • u) = _
    rw [vecEuclideanNorm_smul, abs_neg, abs_of_pos (by positivity), hu, mul_one]
    ring
  have heDot : vecDot e (radialDir B.center p) = -(R / 2) * D := by
    change vecDot ((-(1 / 2 * R)) • u) (radialDir B.center p) = _
    rw [vecDot_comm, vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul, ← vecDot_eq_dotProduct]
    change -(1 / 2 * R) * D = _
    ring
  have hdepth : vecEuclideanNorm (p + e - B.center) ≤ B.radius - r := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hbr
    rw [vecEuclideanNorm_add_sub_center_sq, hp, heNorm, heDot]
    nlinarith only [hprod, sq_nonneg r, sq_nonneg R]
  intro x hx
  have hx' : vecEuclideanNorm (x - (p + e)) < r := by
    simpa only [e, neg_smul, ← sub_eq_add_neg, eBall, mem_ofPred_eq, r] using hx
  have ht := norm_sub_le_path x (p + e) B.center
  change vecEuclideanNorm (x - B.center) < B.radius
  linarith only [ht, hx', hdepth]

theorem attached_via_parents_of_outcome
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1)
    {c : LBall d} (hc : c ∈ L) {Q : Retained d}
    (ho : IsInsertionOutcome t (higherRetained t L c.label.generation) c Q)
    (hn : ∃ y ∈ ballsUnion (higherRetained t L c.label.generation),
      vecEuclideanNorm (c.center - y) < 6 * c.radius) :
    ∃ u : Vec d, IsAttachedVia 0 (obstacleBalls t L) Q.ball (↑Q.parents : Set (LBall d)) u := by
  rcases ho.2.2 with ⟨hfar, _⟩ | ⟨_, hJ, _, hp, _, _⟩
  · obtain ⟨y, hy, hdy⟩ := hn
    exact ((hfar y hy).not_gt hdy).elim
  classical
  obtain ⟨hne, hex, hpair⟩ := (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2
    Q ho hn
  have hQ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mpr ⟨c, hc, ho⟩
  have hR := retained_member_pos hd hH hL ht ht' (show Q.ball ∈ obstacleBalls t L from ⟨Q, hQ, rfl⟩)
  let v (j : Q.parents) := radialDir j.val.center Q.ball.center
  have hpos (j : Q.parents) := retained_member_pos hd hH hL ht ht' (hJ.2.1 j.property).1
  have hinc (j : Q.parents) : vecEuclideanNorm (Q.ball.center - j.val.center) = j.val.radius :=
    norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 j j.property)
  have hunit (j : Q.parents) : vecEuclideanNorm (v j) = 1 :=
    norm_radialDir_of_norm_eq (hpos j) (hinc j)
  have hsm : (d : ℝ) * (5 * gHole S) ≤ 1 / 200 := by linarith only [hgs, hg]
  let : Nonempty (↥Q.parents) := hne.to_subtype
  obtain ⟨_, hu, _⟩ := le_vecDot_normalizedSum_of_dim v hunit (by positivity) hpair hsm (by norm_num)
  refine ⟨normalizedSum v, ⟨?_, ?_, hu, ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hne
    exact ⟨j, hj⟩
  · intro j hj
    exact ⟨(hJ.2.1 hj).1, ho.1.symm ▸ (hJ.2.1 hj).2⟩
  · change eBall Q.ball.center (2 * Q.ball.radius) ∩
      ballsUnion (higherRetained t L Q.ball.label.generation) =
        eBall Q.ball.center (2 * Q.ball.radius) ∩ ballsUnion (↑Q.parents : Set (LBall d))
    rw [ho.1]
    have hw : eBall Q.ball.center (2 * Q.ball.radius) ⊆
        eBall Q.ball.center (3 * Q.ball.radius) := fun x hx =>
      (show vecEuclideanNorm (x - Q.ball.center) < 2 * Q.ball.radius from hx).trans
        (by linarith only [hR])
    have hu := local_parents_union hR hp.1 hJ.2.1 hex
    have he (U : Set (Vec d)) : eBall Q.ball.center (2 * Q.ball.radius) ∩ U =
        eBall Q.ball.center (2 * Q.ball.radius) ∩ (eBall Q.ball.center (3 * Q.ball.radius) ∩ U) := by
      rw [← inter_assoc, inter_eq_left.mpr hw]
    rw [he (ballsUnion _), he (ballsUnion (↑Q.parents : Set (LBall d))), hu]
  · intro j hj
    let i : Q.parents := ⟨j, hj⟩
    have hangle : (99 / 100) / Real.sqrt d ≤ vecDot (v i) (normalizedSum v) :=
      le_vecDot_normalizedSum_ninetyNine v hunit (by positivity) hpair hsm i
    have hdim : 0 < d := by omega
    refine ⟨by rw [hinc i, zero_mul, add_zero], ?_, ?_⟩
    · have hc := (inv_sqrt_two_mul_add_one_le hdim).trans hangle
      have hh := mul_le_mul_of_nonneg_left hc (hpos i).le
      rw [div_eq_mul_inv, hinc i]
      refine hh.trans_eq ?_
      have heq := vecEuclideanNorm_mul_vecDot_radialDir j.center Q.ball.center (normalizedSum v)
      rw [show vecEuclideanNorm (Q.ball.center - j.center) = j.radius from hinc i] at heq
      rw [vecDot_comm (Q.ball.center - j.center)]
      simpa only [v, i, vecDot_comm (radialDir j.center Q.ball.center)] using heq
    · apply parent_lens hdim (hpos i) hR hu (hinc i) _ hangle
      have hsep' := retained_radius_gap hd hH hL hA ht ht' hm ⟨Q, hQ, rfl⟩
        (hJ.2.1 hj).1 (ho.1.symm ▸ (hJ.2.1 hj).2)
      have hds : Real.sqrt d ≤ (d : ℝ) := by
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hdim
        apply le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _)
        rw [Real.sq_sqrt (Nat.cast_nonneg _), pow_two]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hd₁
      have hprod := mul_le_mul_of_nonneg_right hsep' (Real.sqrt_nonneg (d : ℝ))
      have hsm' : gHole S * Real.sqrt d ≤ 1 := by
        have hh := mul_le_mul_of_nonneg_left hds hg.le
        linarith only [hh, hgs, hg]
      exact hprod.trans (by
        rw [mul_right_comm]
        exact mul_le_of_le_one_left (hpos i).le hsm')

/-- The parents of the construction witness `d.attached`(i) with offset `0` (Section 7). -/
theorem fixed_parents_attach (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t => ∀ Q ∈ retained t L, Q.parents.Nonempty →
      ∃ u : PDE.Vec d,
        IsAttachedVia 0 (obstacleBalls t L) Q.ball (↑Q.parents : Set (LBall d)) u := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht' Q hQ hne
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  rcases ho.2.2 with ⟨_, hroot⟩ | ⟨hn, _⟩
  · simp [hroot] at hne
  · exact attached_via_parents_of_outcome hd hH hL hA ht ht' hsep hm hg hgs hc ho hn

end IsotropicDrift.Construction
