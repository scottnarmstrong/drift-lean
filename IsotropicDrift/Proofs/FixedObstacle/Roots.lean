/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Attachment
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Foundations.GeomGram.Basic
import Mathlib.Tactic.Linarith

/-!
# Roots and the local attached-union condition of the fixed obstacle
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

private theorem not_root_of_frontier {B : LBall d} (hB : 0 < B.radius)
    (hp : B.center ∈ frontier (ballsUnion (higherRetained t L B.label.generation))) :
    ¬ IsRootBall (obstacleBalls t L) B := by
  have hb : B.center ∈ eBall B.center (2.4 * B.radius) := by
    change vecEuclideanNorm (B.center - B.center) < _
    rw [sub_self, vecEuclideanNorm_zero_vec]
    positivity
  exact ((mem_closure_iff.mp (frontier_subset_closure hp)) _ (isOpen_eBall _ _) hb).ne_empty

theorem fixed_local_attachment_data
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
    (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
      (Q.ball = c.dilate t ∨ Q.ball.center ∈
        frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
    IsRescaledList H (2 * cRad d * cAttach d) (obstacleBalls t L) ∧
    AttachedClauseI 0 (obstacleBalls t L) ∧
    ∀ Q ∈ retained t L,
      (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
      (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅) := by
  have hinj := retained_label_injOn hd hH hL hA ht ht' hsep hm hg hgs
  have gen := list_generation_le hH hL
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c _ P hP Q hQ
    exact hinj hP.1 hQ.1 (hP.2.trans hQ.2.symm)
  · intro Q hQ
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n gen Q).mp hQ
    refine ⟨c, hc, ho.1, ?_⟩
    rcases ho.2.2 with ⟨_, hroot⟩ | ⟨_, _, _, hstr, _, _⟩
    · exact Or.inl (congrArg Retained.ball hroot)
    · exact Or.inr hstr.1
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ he
    exact congrArg Retained.ball (hinj hP hQ he)
  · intro B hB
    obtain ⟨hβ, hlo, hhi, hbc⟩ := retained_member_bounds hd hH hL hA ht ht' hB
    have hβpos := (hH.1.1 _ hβ).1
    have hcoef : cRad d * cAttach d ≤ 2 * cRad d * cAttach d := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left
        (mul_nonneg (cRad_pos d).le (zero_le_one.trans (one_le_cAttach d))) (by norm_num)
    have hβlo : B.label.radius ≤ B.radius :=
      (le_mul_of_one_le_left hβpos.le (by norm_num)).trans hlo
    exact ⟨hβ, hβlo, hhi.trans (mul_le_mul_of_nonneg_right hcoef hβpos.le),
      hbc.trans (mul_le_mul_of_nonneg_right hcoef hβpos.le)⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n gen Q).mp hQ
    rcases ho.2.2 with ⟨hfar, hroot⟩ | ⟨hn, _⟩
    · exact Or.inl (root_of_far_outcome (list_radius_pos hH hL hc) ht' ho.1 hfar hroot)
    · obtain ⟨u, hu⟩ := attached_via_parents_of_outcome hd hH hL hA ht ht'
        hsep hm hg hgs hc ho hn
      exact Or.inr ⟨↑Q.parents, u, hu⟩
  · intro Q hQ
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n gen Q).mp hQ
    have hρ := list_radius_pos hH hL hc
    rcases ho.2.2 with ⟨hfar, hroot⟩ | ⟨hn, _, _, hstr, _, hr⟩
    · have h := root_of_far_outcome hρ ht' ho.1 hfar hroot
      exact ⟨⟨fun _ => ⟨c, hc, congrArg Retained.ball hroot⟩, fun _ => h⟩,
        ⟨fun _ => congrArg Retained.parents hroot, fun _ => h⟩⟩
    · have hR := retained_member_pos hd hH hL ht ht' (show Q.ball ∈ obstacleBalls t L from
        ⟨Q, hQ, rfl⟩)
      have hnr : ¬ IsRootBall (obstacleBalls t L) Q.ball :=
        not_root_of_frontier hR (ho.1.symm ▸ hstr.1)
      have hne := ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q ho hn).1
      refine ⟨⟨fun h => (hnr h).elim, ?_⟩,
        ⟨fun h => (hnr h).elim, fun h => (Finset.nonempty_iff_ne_empty.mp hne h).elim⟩⟩
      rintro ⟨c', hc', hcQ⟩
      have he : c' = c := hL.1 hc' hc ((congrArg LBall.label hcQ).symm.trans ho.1)
      subst c'
      have hr' : Q.ball.radius = t * c.radius := congrArg LBall.radius hcQ
      have hpow : (1 : ℝ) ≤ 12 ^ Q.parents.card := one_le_pow₀ (by norm_num)
      have hlow := mul_le_mul_of_nonneg_right (add_le_add hpow (le_refl (3 : ℝ))) hρ.le
      have hhi := mul_le_mul_of_nonneg_right ht' hρ.le
      exfalso
      linarith only [hr, hr', hlow, hhi, hρ]

end IsotropicDrift.Construction
