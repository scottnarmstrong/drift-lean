/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radii, parent normals, and containment of fixed obstacles
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

theorem retained_label_injOn
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    Set.InjOn (fun Q : Retained d => Q.ball.label) (retained t L) := by
  intro P hP Q hQ hPQ
  have hn := list_generation_le hH hL
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n hn P).mp hP
  obtain ⟨b, hb, ho'⟩ := (mem_retained_iff t L n hn Q).mp hQ
  have he := hL.1 hc hb (ho.1.symm.trans (hPQ.trans ho'.1))
  subst b
  rcases (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).1 with hsub | hU
  · exact (ho.2.1 hsub).elim
  · obtain ⟨F, _, hF⟩ := hU
    exact (hF P ho).trans (hF Q ho').symm

theorem listUnion_subset_fixedObstacle
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    listUnion t L ⊆ fixedObstacle t L := by
  intro x hx
  simp only [listUnion, mem_iUnion, exists_prop] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  change x ∈ ballsUnion (obstacleBalls t L)
  rcases (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).1 with hsub | hU
  · obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp (hsub hxc)
    exact mem_ballsUnion.mpr ⟨B, hB.1, hxB⟩
  · obtain ⟨Q, hQ, _⟩ := hU
    have hQmem := (mem_retained_iff t L n (list_generation_le hH hL) Q).mpr ⟨c, hc, hQ⟩
    exact mem_ballsUnion.mpr ⟨Q.ball, ⟨Q, hQmem, rfl⟩,
      (outcome_bounds hd (list_radius_pos hH hL hc) ht ht' hQ).2.2.2 hxc⟩

theorem root_of_far_outcome {c : LBall d} {Q : Retained d}
    (hρ : 0 < c.radius) (ht' : t ≤ 2.50)
    (hlabel : Q.ball.label = c.label)
    (hfar : ∀ y ∈ ballsUnion (higherRetained t L c.label.generation),
      6 * c.radius ≤ vecEuclideanNorm (c.center - y))
    (hroot : Q = ⟨c.dilate t, ∅⟩) :
    IsRootBall (obstacleBalls t L) Q.ball := by
  change eBall Q.ball.center (2.4 * Q.ball.radius) ∩
    ballsUnion (higherRetained t L Q.ball.label.generation) = ∅
  rw [hlabel]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxU⟩
  have h := hfar x hxU
  rw [vecEuclideanNorm_sub_comm c.center x] at h
  have hx' : vecEuclideanNorm (x - c.center) < 2.4 * (t * c.radius) := by
    simpa only [hroot, LBall.dilate, eBall, mem_ofPred_eq] using hx
  have h2 := mul_le_mul_of_nonneg_right ht' hρ.le
  linarith only [h, hx', h2]

/-- **`p.fixed`, radii** (Section 7): the retained balls form a `C_rad C_attach`-rescaled list,
with `1.05 r̃_β ≤ b`. -/
theorem fixed_radii (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ H _ L t =>
      IsRescaledList H (cRad d * cAttach d) (obstacleBalls t L) ∧
        ∀ B ∈ obstacleBalls t L, 1.05 * B.label.radius ≤ B.radius := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht'
  have hi := retained_label_injOn hd hH hL hA ht ht' hsep hm hg hgs
  have hb {B : LBall d} (hB : B ∈ obstacleBalls t L) :=
    retained_member_bounds hd hH hL hA ht ht' hB
  refine ⟨⟨?_, ?_⟩, fun B hB => (hb hB).2.1⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ he
    exact congrArg Retained.ball (hi hP hQ he)
  · intro B hB
    obtain ⟨hβ, hlo, hhi, hdist⟩ := hb hB
    have hβpos := (hH.1.1 _ hβ).1
    exact ⟨hβ, (le_mul_of_one_le_left hβpos.le (by norm_num)).trans hlo, hhi, hdist⟩

/-- **`p.fixed`(a)** (Section 7). -/
theorem fixed_parents (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S _ _ _ L t => ∀ Q ∈ retained t L,
      ¬ IsRootBall (obstacleBalls t L) Q.ball →
      Q.parents.card ≤ d ∧
      ∀ j ∈ Q.parents, j ∈ obstacleBalls t L ∧
        PDE.vecEuclideanNorm (Q.ball.center - j.center) = j.radius ∧
        ∀ j' ∈ Q.parents, j ≠ j' →
          |PDE.vecDot (j.radius⁻¹ • (Q.ball.center - j.center))
            (j'.radius⁻¹ • (Q.ball.center - j'.center))| ≤ Real.sqrt (gHole S) := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht' Q hQ hnroot
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  rcases ho.2.2 with ⟨hfar, hroot⟩ | ⟨hnear, hJ, _, hp, _, _⟩
  · exact (hnroot (root_of_far_outcome (list_radius_pos hH hL hc) ht' ho.1 hfar hroot)).elim
  have hpair := ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q ho hnear).2.2
  have hinc (B : LBall d) (hB : B ∈ Q.parents) :
      vecEuclideanNorm (Q.ball.center - B.center) = B.radius :=
    norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 B hB)
  refine ⟨hJ.1, fun j hj => ⟨(hJ.2.1 hj).1, hinc j hj, ?_⟩⟩
  intro j' hj' hne
  rw [← radialDir_eq_of_norm_eq (hinc j hj), ← radialDir_eq_of_norm_eq (hinc j' hj')]
  have hcos := hpair (i := ⟨j, hj⟩) (j := ⟨j', hj'⟩) (fun h => hne (congrArg Subtype.val h))
  apply hcos.trans
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hg.le]
  have hg' := small_gHole hg hgs
  have h := mul_le_mul_of_nonneg_right hg' hg.le
  nlinarith only [h, hg]

/-- **`p.fixed`(b)** (Section 7). -/
theorem fixed_sandwich (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S _ _ _ L t =>
      listUnion t L ⊆ fixedObstacle t L ∧
        fixedObstacle t L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) L := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht'
  refine ⟨listUnion_subset_fixedObstacle hd hH hL hA ht ht' hsep hm hg hgs, ?_⟩
  let F := 1 + 10 * Real.sqrt (gHole S)
  have hF : 0 < F := by unfold F; positivity
  have hFgap : 1 + F * gHole S ≤ F := by
    have hgsqrt : Real.sqrt (gHole S) ≤ 1 / 1000 := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
      rw [Real.sq_sqrt hg.le]
      exact (small_gHole hg hgs).trans (by norm_num)
    have hgg : gHole S ≤ Real.sqrt (gHole S) := by
      calc
        _ = Real.sqrt (gHole S) ^ 2 := (Real.sq_sqrt hg.le).symm
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hgsqrt.trans (by norm_num))
    have hF₂ : F ≤ 2 := by unfold F; linarith only [hgsqrt]
    have hh := mul_le_mul_of_nonneg_right hF₂ hg.le
    unfold F
    linarith only [hh, hgg, Real.sqrt_nonneg (gHole S)]
  have hn := list_generation_le hH hL
  have enclosure (m : ℕ) (B : LBall d) (hB : B ∈ obstacleBalls t L)
      (hmB : n - B.label.generation = m) :
      eBall B.center (F * B.radius) ⊆ listUnion (F * t) L := by
    induction m using Nat.strong_induction_on generalizing B with
    | h m ih =>
      obtain ⟨Q, hQ, rfl⟩ := hB
      obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n hn Q).mp hQ
      rcases ho.2.2 with ⟨_, hroot⟩ | ⟨hnear, hJ, _, hp, _, _⟩
      · intro x hx
        simp only [listUnion, mem_iUnion, exists_prop]
        exact ⟨c, hc, by simpa only [hroot, LBall.dilate, mul_assoc] using hx⟩
      · obtain ⟨j, hj⟩ := ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2
          Q ho hnear).1
        have hU := hJ.2.1 hj
        have hpos := retained_member_pos hd hH hL ht ht' hU.1
        have hgen : Q.ball.label.generation < j.label.generation := ho.1.symm ▸ hU.2
        have hgap := retained_radius_gap hd hH hL hA ht ht' hm ⟨Q, hQ, rfl⟩ hU.1 hgen
        have hβ := (retained_member_bounds hd hH hL hA ht ht' hU.1).1
        have hgen' := (hH.1.1 _ hβ).2.2
        have hnear' := norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 j hj)
        apply Subset.trans _ (ih _ (by omega) j hU.1 rfl)
        intro x hx
        change vecEuclideanNorm (x - Q.ball.center) < F * Q.ball.radius at hx
        change vecEuclideanNorm (x - j.center) < F * j.radius
        calc
          _ ≤ vecEuclideanNorm (x - Q.ball.center) + vecEuclideanNorm (Q.ball.center - j.center) :=
            norm_sub_le_path x _ _
          _ < F * Q.ball.radius + j.radius := add_lt_add_of_lt_of_le hx hnear'.le
          _ ≤ F * (gHole S * j.radius) + j.radius :=
            add_le_add (mul_le_mul_of_nonneg_left hgap hF.le) le_rfl
          _ = (1 + F * gHole S) * j.radius := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hFgap hpos.le
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
  have hBpos := retained_member_pos hd hH hL ht ht' hB
  have hFone : 1 ≤ F := by unfold F; linarith only [Real.sqrt_nonneg (gHole S)]
  exact enclosure _ B hB rfl (show vecEuclideanNorm (x - B.center) < F * B.radius from
    (show vecEuclideanNorm (x - B.center) < B.radius from hxB).trans_le
      (le_mul_of_one_le_left hBpos.le hFone))

/-- **`p.fixed`(c)** (Section 7). -/
theorem fixed_buffer (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t₁ => ∀ t₂ : ℝ, t₁ < t₂ → t₂ ≤ 2.50 → t₁ / 25 ≤ t₂ - t₁ →
      ∀ B ∈ obstacleBalls t₁ L, eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L tlist t₁ ht₁ ht₁' t₂ ht12 ht₂ htgap
  have hL₂ := listUnion_subset_fixedObstacle hd hH tlist hA (ht₁.trans ht12.le) ht₂ hsep hm hg hgs
  suffices main : ∀ m (B : LBall d), B ∈ obstacleBalls t₁ L → n - B.label.generation = m →
      eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L by
    intro B hB
    exact main _ B hB rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro B ⟨Q, hQ, rfl⟩ hmB
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t₁ L n (list_generation_le hH tlist) Q).mp hQ
    rcases ho.2.2 with ⟨_, hroot⟩ | ⟨hnear, hJ, _, hp, _, _⟩
    · intro x hx
      apply hL₂
      simp only [listUnion, mem_iUnion, exists_prop]
      refine ⟨c, hc, ?_⟩
      have hx' : vecEuclideanNorm (x - c.center) < 1.02 * (t₁ * c.radius) := by
        simpa only [hroot, LBall.dilate, eBall, mem_ofPred_eq] using hx
      have hρ := list_radius_pos hH tlist hc
      rw [← mul_assoc] at hx'
      exact hx'.trans_le (mul_le_mul_of_nonneg_right (by linarith only [htgap, ht₁]) hρ.le)
    · obtain ⟨j, hj⟩ := ((fixed_insertion_geometry hd hH tlist hA ht₁ ht₁' hsep hm hg hgs c hc).2
          Q ho hnear).1
      have hU := hJ.2.1 hj
      have hpos := retained_member_pos hd hH tlist ht₁ ht₁' hU.1
      have hgen : Q.ball.label.generation < j.label.generation := ho.1.symm ▸ hU.2
      have hgap := retained_radius_gap hd hH tlist hA ht₁ ht₁' hm ⟨Q, hQ, rfl⟩ hU.1 hgen
      have hβ := (retained_member_bounds hd hH tlist hA ht₁ ht₁' hU.1).1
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
