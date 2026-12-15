/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.FixedObstacle.Steps

/-! # Pointwise fixed-obstacle geometry for the gradient estimate

The proofs of `fixed_radii` and `fixed_buffer` in
`Proofs/FixedObstacle/Containment.lean` are used here at their explicit thresholds.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
  {H : Set (Label d)} {A : ℝ} {L : Set (LBall d)}

/-- The retained balls are rescaled at explicit separation and base-scale thresholds
(Section 7, Section 8). -/
theorem gradient_fixed_radii (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) {t : ℝ}
    (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    IsRescaledList H (cRad d * cAttach d) (obstacleBalls t L) := by
  have hi := retained_label_injOn hd hH hL hA ht ht' hsep hm hg hgs
  constructor
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ he
    exact congrArg Retained.ball (hi hP hQ he)
  · intro B hB
    obtain ⟨hβ, hlo, hhi, hdist⟩ := retained_member_bounds hd hH hL hA ht ht' hB
    have hβpos := (hH.1.1 _ hβ).1
    exact ⟨hβ, (le_mul_of_one_le_left hβpos.le (by norm_num)).trans hlo, hhi, hdist⟩

/-- The outer buffer at explicit separation and base-scale thresholds (Section 7, Section 8). -/
theorem gradient_fixed_buffer (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) {t₁ t₂ : ℝ}
    (ht₁ : 1.05 ≤ t₁) (ht12 : t₁ < t₂) (ht₂ : t₂ ≤ 2.50) (htgap : t₁ / 25 ≤ t₂ - t₁)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    ∀ B ∈ obstacleBalls t₁ L, eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L := by
  have ht₁' := ht12.le.trans ht₂
  have hL₂ := listUnion_subset_fixedObstacle hd hH hL hA (ht₁.trans ht12.le) ht₂ hsep hm hg hgs
  suffices main : ∀ m (B : LBall d), B ∈ obstacleBalls t₁ L → n - B.label.generation = m →
      eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L by
    intro B hB
    exact main _ B hB rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro B ⟨Q, hQ, rfl⟩ hmB
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t₁ L n (list_generation_le hH hL) Q).mp hQ
    rcases ho.2.2 with ⟨_, hroot⟩ | ⟨hnear, hJ, _, hp, _, _⟩
    · intro x hx
      apply hL₂
      simp only [listUnion, mem_iUnion, exists_prop]
      refine ⟨c, hc, ?_⟩
      have hx' : vecEuclideanNorm (x - c.center) < 1.02 * (t₁ * c.radius) := by
        simpa only [hroot, LBall.dilate, eBall, mem_ofPred_eq] using hx
      have hρ := list_radius_pos hH hL hc
      rw [← mul_assoc] at hx'
      exact hx'.trans_le (mul_le_mul_of_nonneg_right (by linarith only [htgap, ht₁]) hρ.le)
    · obtain ⟨j, hj⟩ := ((fixed_insertion_geometry hd hH hL hA ht₁ ht₁' hsep hm hg hgs c hc).2
          Q ho hnear).1
      have hU := hJ.2.1 hj
      have hpos := retained_member_pos hd hH hL ht₁ ht₁' hU.1
      have hgen : Q.ball.label.generation < j.label.generation := ho.1.symm ▸ hU.2
      have hgap := retained_radius_gap hd hH hL hA ht₁ ht₁' hm ⟨Q, hQ, rfl⟩ hU.1 hgen
      have hβ := (retained_member_bounds hd hH hL hA ht₁ ht₁' hU.1).1
      have hgen' := (hH.1.1 _ hβ).2.2
      have hnear' := norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 j hj)
      have hgsmall := mul_le_mul_of_nonneg_right (small_gHole hg hgs) hpos.le
      apply Subset.trans _ (ih _ (by omega) j hU.1 rfl)
      intro x hx
      change vecEuclideanNorm (x - Q.ball.center) < 1.02 * Q.ball.radius at hx
      change vecEuclideanNorm (x - j.center) < 1.02 * j.radius
      have htri := norm_sub_le_path x Q.ball.center j.center
      linarith only [htri, hx, hnear', hgap, hgsmall, hpos]

end IsotropicDrift.Construction
