/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Attachment
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Clearance geometry of the retained labels

The center and radius of a retained label are those of the physical ball,
whereas the label attached to a list member carries the nominal geometry.
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d n : ℕ} {p : ConstructionParams d} {Bs : Set (Label d)}

/-- Positive radii, generation range, radius gaps, and same-generation
separation for the physical balls of a fixed obstacle (Section 8). -/
theorem clearing_retained_spacing (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1) :
    (∀ β ∈ Bs, 0 < β.radius ∧ 9 ≤ β.generation ∧ β.generation ≤ n) ∧
    (∀ β ∈ Bs, ∀ β' ∈ Bs, β.generation < β'.generation →
      β.radius ≤ gHole p.S * β'.radius) ∧
    (∀ β ∈ Bs, ∀ β' ∈ Bs, β ≠ β' → β.generation = β'.generation →
      (p.K.rSep / (2 * cRad d * cAttach d) - 1) * (β.radius + β'.radius) ≤
        vecEuclideanNorm (β.center - β'.center)) := by
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  have hRes := (fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs).2.2.1
  change _ ∧ _ ∧ (∀ β ∈ LBall.toLabel '' obstacleBalls t L, ∀ β' ∈ _, _)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    have h := hH.1.1 B.label (hRes.2 B hB).1
    exact ⟨retained_member_pos hd hH hL ht ht' hB, h.2.1, h.2.2⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨D, hD, rfl⟩ h
    exact retained_radius_gap hd hH hL hA ht ht' hm hB hD h
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨D, hD, rfl⟩ hne hgen
    have hne' : B.label ≠ D.label := fun he => hne (congrArg LBall.toLabel (hRes.1 hB hD he))
    obtain ⟨hBH, hBmin, hBmax, hBc⟩ := hRes.2 B hB
    obtain ⟨hDH, hDmin, hDmax, hDc⟩ := hRes.2 D hD
    let T := 2 * cRad d * cAttach d
    have hT : 0 < T :=
      mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
    have hTsep : T ≤ p.K.rSep := by
      have hC : 0 < cRad d * cAttach d :=
        mul_pos (cRad_pos d) (zero_lt_one.trans_le (one_le_cAttach d))
      dsimp [T]
      linarith only [hsep, hC]
    have hcoef : 0 ≤ p.K.rSep / T - 1 := sub_nonneg.mpr
      ((le_div_iff₀ hT).mpr (by rwa [one_mul]))
    have h₀ := hH.2.1 _ hBH _ hDH hne' hgen
    have h₁ := norm_sub_le_path B.label.center B.center D.label.center
    have h₂ := norm_sub_le_path B.center D.center D.label.center
    rw [vecEuclideanNorm_sub_comm B.label.center B.center] at h₁
    change (p.K.rSep / T - 1) * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center)
    calc
      _ ≤ (p.K.rSep / T - 1) * (T * B.label.radius + T * D.label.radius) :=
        mul_le_mul_of_nonneg_left (add_le_add hBmax hDmax) hcoef
      _ = p.K.rSep * (B.label.radius + D.label.radius) -
          (T * B.label.radius + T * D.label.radius) := by field_simp
      _ ≤ _ := by linarith only [h₀, h₁, h₂, hBc, hDc]

/-- Each retained double sees either no older open balls or exactly the union
of its tangent parents, with the angles of Section 8. -/
theorem clearing_retained_parents (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1)
    {β : Label d} (hβ : β ∈ Bs) :
    ∃ P : Finset (Label d), P.card ≤ d ∧
      (∀ γ ∈ P, γ ∈ Bs ∧ β.generation < γ.generation ∧ 0 < γ.radius ∧
        β.radius ≤ gHole p.S * γ.radius ∧ vecEuclideanNorm (β.center - γ.center) = γ.radius) ∧
      (↑P : Set (Label d)).Pairwise (fun γ γ' =>
        |vecDot (γ.radius⁻¹ • (β.center - γ.center)) (γ'.radius⁻¹ • (β.center - γ'.center))|
          ≤ Real.sqrt (gHole p.S)) ∧
      eBall β.center (2 * β.radius) ∩ ballsSet {γ ∈ Bs | β.generation < γ.generation} =
        eBall β.center (2 * β.radius) ∩ ballsSet (↑P : Set (Label d)) := by
  classical
  have hGap := (clearing_retained_spacing hd hBs hsep hm hg hgs).2.1
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  obtain ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩ := hβ
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  have hr := retained_member_pos hd hH hL ht ht' (show Q.ball ∈ obstacleBalls t L from ⟨Q, hQ, rfl⟩)
  have image_eq (J : Set (LBall d)) :
      ballsSet (LBall.toLabel '' J) = ballsUnion J := by
    ext x
    simp only [ballsSet, mem_iUnion, mem_ballsUnion]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, hx⟩
    · rintro ⟨B, hB, hx⟩
      exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩
  have hOlder : {γ ∈ retainedLabels t L | Q.ball.toLabel.generation < γ.generation} =
      LBall.toLabel '' higherRetained t L Q.ball.label.generation := by
    ext γ
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hgen⟩
      exact ⟨B, ⟨hB, hgen⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hgen⟩, rfl⟩
      exact ⟨⟨B, hB, rfl⟩, hgen⟩
  rcases ho.2.2 with ⟨hfar, hQroot⟩ | ⟨hnear, hJ, _, hp, _, _⟩
  · refine ⟨∅, by simp, by simp, by simp, ?_⟩
    have hroot := root_of_far_outcome (list_radius_pos hH hL hc) ht' ho.1 hfar hQroot
    rw [hOlder, image_eq]
    have he : eBall Q.ball.center (2 * Q.ball.radius) ∩
        ballsUnion (higherRetained t L Q.ball.label.generation) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      rw [← hroot]
      exact inter_subset_inter_left _ fun x hx =>
        (show vecEuclideanNorm (x - Q.ball.center) < 2 * Q.ball.radius from hx).trans
          (by linarith only [hr])
    simpa [LBall.toLabel, ballsSet] using he
  · obtain ⟨u, hu⟩ := attached_via_parents_of_outcome hd hH hL hA ht ht' hsep hm hg hgs hc ho hnear
    have hpair := ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q ho hnear).2.2
    have hcos : 5 * gHole p.S ≤ Real.sqrt (gHole p.S) := by
      have hsmall := small_gHole hg hgs
      apply le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hg.le]
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hg.le, hg]
    refine ⟨Q.parents.image LBall.toLabel, Finset.card_image_le.trans hJ.1, ?_, ?_, ?_⟩
    · rintro _ hγ
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hRet, hGen⟩ := hu.2.1 B hB
      have hphys : B.toLabel ∈ retainedLabels t L := ⟨B, hRet, rfl⟩
      exact ⟨hphys, hGen, retained_member_pos hd hH hL ht ht' hRet,
        hGap _ ⟨Q.ball, ⟨Q, hQ, rfl⟩, rfl⟩ _ hphys hGen,
        norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 B hB)⟩
    · intro γ hγ γ' hγ' hne
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hγ'
      have hinc (E : LBall d) (hE : E ∈ Q.parents) :
          vecEuclideanNorm (Q.ball.center - E.center) = E.radius :=
        norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 E hE)
      change |vecDot (B.radius⁻¹ • (Q.ball.center - B.center))
        (D.radius⁻¹ • (Q.ball.center - D.center))| ≤ _
      rw [← radialDir_eq_of_norm_eq (hinc B hB), ← radialDir_eq_of_norm_eq (hinc D hD)]
      exact (hpair (i := ⟨B, hB⟩) (j := ⟨D, hD⟩)
        (fun he => hne (congrArg (fun b : Q.parents => b.val.toLabel) he))).trans hcos
    · rw [hOlder, Finset.coe_image, image_eq, image_eq]
      exact hu.2.2.2.1

end IsotropicDrift.Construction
