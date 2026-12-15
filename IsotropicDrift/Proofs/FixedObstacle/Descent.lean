/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.EarlierNormals
import IsotropicDrift.Proofs.FixedObstacle.Exclusion
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.UniqueBirth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exposed-sphere descent and uniqueness of orthogonal insertion
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

theorem forHierarchyScales_fixed_geometry
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ∀ K α (S : ScaleParameters K α),
      100 * (cRad d * cAttach d) ≤ K.rSep → 100 ≤ K.tau α * S.mBase →
      0 < gHole S → 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1 → Ψ K α S) :
    ForHierarchyScales d Ψ := by
  let C := 2 * cRad d * cAttach d
  have hC : 0 < C := by
    unfold C
    exact mul_pos (mul_pos (by norm_num) (cRad_pos d))
      (zero_lt_one.trans_le (one_le_cAttach d))
  let D := 1000000 * ((d : ℝ) + 1) * C
  have hD : 0 < D := by unfold D; positivity
  apply forHierarchyScales_of_thresholds (100 * (cRad d * cAttach d)) D⁻¹ (inv_pos.mpr hD)
  intro K α S _ _ hsep hm hγ
  have hg : 0 < gHole S := mul_pos hC (gammaStar_pos S)
  refine h K α S hsep hm hg ?_
  change 1000000 * ((d : ℝ) + 1) * (C * gammaStar S) ≤ 1
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hγ hD.le).trans_eq (mul_inv_cancel₀ hD.ne')

theorem small_gHole (hg : 0 < gHole S)
    (hgsmall : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    gHole S ≤ 1 / 1000000 := by
  have h := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hg.le
  linarith only [hgsmall, h]

private theorem same_outcome_of_excluded_spheres {c : LBall d} {U : Set (LBall d)}
    {Q Q' : Retained d} (hρ : 0 < c.radius)
    (hpos : ∀ B ∈ U, 0 < B.radius)
    {g : ℝ} (hg : 0 < g) (hgsmall : 1000000 * ((d : ℝ) + 1) * g ≤ 1)
    (hscale : ∀ B ∈ U, Q.ball.radius ≤ g * B.radius)
    (hQ : IsInsertionOutcome t U c Q) (hQ' : IsInsertionOutcome t U c Q')
    (hinfo : Q.parents.Nonempty ∧
      (∀ B ∈ U, B ∉ Q.parents →
        Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius))) ∧
      Pairwise fun i j : Q.parents =>
        |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤
          5 * g)
    (hn : ∃ y ∈ ballsUnion U, vecEuclideanNorm (c.center - y) < 6 * c.radius) :
    Q' = Q := by
  have attached {P : Retained d} (hP : IsInsertionOutcome t U c P) :
      IsAdmissibleStratum U c.center c.radius P.parents ∧
        (∀ J, IsAdmissibleStratum U c.center c.radius J → J.card ≤ P.parents.card) ∧
        P.ball.center ∈ sphereStratum (ballsUnion U) P.parents ∧
        (∀ q ∈ sphereStratum (ballsUnion U) P.parents,
          vecEuclideanNorm (P.ball.center - c.center) ≤ vecEuclideanNorm (q - c.center)) ∧
        P.ball.radius = (12 ^ P.parents.card + 3) * c.radius := by
    rcases hP.2.2 with ⟨hfar, _⟩ | ⟨_, h⟩
    · obtain ⟨y, hy, hdy⟩ := hn
      exact ((hfar y hy).not_gt hdy).elim
    · exact h
  obtain ⟨hJ, hmax, hp, hmin, hr⟩ := attached hQ
  obtain ⟨hJ', hmax', hp', hmin', hr'⟩ := attached hQ'
  have hc : Q'.parents.card = Q.parents.card := le_antisymm (hmax _ hJ') (hmax' _ hJ)
  obtain ⟨q, hq, hqclose⟩ := hJ.2.2
  have hclose := (hmin q hq).trans_lt hqclose
  obtain ⟨q', hq', hqclose'⟩ := hJ'.2.2
  have hclose' := (hmin' q' hq').trans_lt hqclose'
  rw [hc] at hclose'
  have hR : 0 < Q.ball.radius := by rw [hr]; positivity
  have hnear : vecEuclideanNorm (Q.ball.center - c.center) < Q.ball.radius := by
    rw [hr, add_mul]
    linarith only [hclose, hρ]
  have hp'W : Q'.ball.center ∈ eBall Q.ball.center (3 * Q.ball.radius) := by
    change vecEuclideanNorm (Q'.ball.center - Q.ball.center) < _
    have htri := norm_sub_le_path Q'.ball.center c.center Q.ball.center
    rw [vecEuclideanNorm_sub_comm c.center] at htri
    rw [hr, add_mul]
    linarith only [htri, hclose, hclose', hρ,
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) Q.parents.card) hρ.le]
  have hparents : Q'.parents = Q.parents := by
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro B hB
    by_contra hnB
    exact Set.disjoint_left.mp (hinfo.2.1 B (hJ'.2.1 hB) hnB)
      (mem_iInter₂.mp hp'.2 B hB) hp'W
  rw [hparents] at hp' hmin' hr'
  have htie := le_antisymm (hmin _ hp') (hmin' _ hp)
  have hcent := eq_of_close_nearest_in_stratum hR hJ.2.1 hpos hinfo.1 hp hinfo.2.1 hg
    hgsmall hJ.1 hscale hinfo.2.2 hp' hnear hmin htie
  have hlabel := hQ'.1.trans hQ.1.symm
  have hradius := hr'.trans hr.symm
  rcases Q with ⟨⟨B, p, r⟩, J⟩
  rcases Q' with ⟨⟨B', p', r'⟩, J'⟩
  congr
  exact hcent.symm

theorem fixed_insertion_geometry
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgsmall : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1)
    (c : LBall d) (hc : c ∈ L) :
    ((eBall c.center (t * c.radius) ⊆ ballsUnion (higherRetained t L c.label.generation)) ∨
      ∃! Q, IsInsertionOutcome t (higherRetained t L c.label.generation) c Q) ∧
    ∀ Q : Retained d, IsInsertionOutcome t (higherRetained t L c.label.generation) c Q →
      (∃ y ∈ ballsUnion (higherRetained t L c.label.generation),
        vecEuclideanNorm (c.center - y) < 6 * c.radius) →
      Q.parents.Nonempty ∧
      (∀ B ∈ higherRetained t L c.label.generation, B ∉ Q.parents →
        Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius))) ∧
      Pairwise fun i j : Q.parents =>
        |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤
          5 * gHole S := by
  have hn := list_generation_le hH hL
  have hg' := small_gHole hg hgsmall
  have hsmall : gHole S ≤ 1 / 100 := hg'.trans (by norm_num)
  generalize hdist : n - c.label.generation = m
  induction m using Nat.strong_induction_on generalizing c with
  | h m ih =>
    let k := c.label.generation
    let U := higherRetained t L k
    have hρ := list_radius_pos hH hL hc
    have hcgen := hn c hc
    have hinj : Set.InjOn LBall.label U := by
      intro B hB D hD hBD
      obtain ⟨P, hP, rfl⟩ := hB.1
      obtain ⟨Q, hQ, rfl⟩ := hD.1
      obtain ⟨a, ha, ho⟩ := (mem_retained_iff t L n hn P).mp hP
      obtain ⟨b, hb, ho'⟩ := (mem_retained_iff t L n hn Q).mp hQ
      have heq := hL.1 ha hb (ho.1.symm.trans (hBD.trans ho'.1))
      subst b
      have hak : k < a.label.generation := ho.1 ▸ hB.2
      have han := hn a ha
      have ham : n - a.label.generation < m := by omega
      rcases (ih _ ham a ha rfl).1 with hsub | ⟨F, _, hu⟩
      · exact (ho.2.1 hsub).elim
      · exact congrArg Retained.ball ((hu P ho).trans (hu Q ho').symm)
    have hloc := locallyFinite_retained_of_injOn hd hH hL hA ht ht'
      (show U ⊆ obstacleBalls t L from fun _ hB => hB.1) hinj
    have hpos : ∀ B ∈ U, 0 < B.radius :=
      fun B hB => retained_member_pos hd hH hL ht ht' hB.1
    have hprevious (a : LBall d) (ha : a ∈ L) (hak : k < a.label.generation) :
        ∀ P : Retained d,
          IsInsertionOutcome t (higherRetained t L a.label.generation) a P →
          (∃ y ∈ ballsUnion (higherRetained t L a.label.generation),
            vecEuclideanNorm (a.center - y) < 6 * a.radius) →
          ∀ E ∈ higherRetained t L a.label.generation, E ∉ P.parents →
            Disjoint (frontier E.ball) (eBall P.ball.center (3 * P.ball.radius)) := by
      have han := hn a ha
      have ham : n - a.label.generation < m := by omega
      exact fun P hP hnear => ((ih _ ham a ha rfl).2 P hP hnear).2.1
    have hgap (Q : Retained d) (hQ : IsInsertionOutcome t U c Q) (B : LBall d) (hB : B ∈ U) :
        Q.ball.radius ≤ gHole S * B.radius := by
      have hQmem := (mem_retained_iff t L n hn Q).mpr ⟨c, hc, hQ⟩
      exact retained_radius_gap hd hH hL hA ht ht' hm ⟨Q, hQmem, rfl⟩ hB.1 (hQ.1.symm ▸ hB.2)
    have hinfo (Q : Retained d) (hQ : IsInsertionOutcome t U c Q)
        (hnear : ∃ y ∈ ballsUnion U, vecEuclideanNorm (c.center - y) < 6 * c.radius) :
        Q.parents.Nonempty ∧
        (∀ B ∈ U, B ∉ Q.parents →
          Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius))) ∧
        Pairwise fun i j : Q.parents =>
          |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤
            5 * gHole S := by
      rcases hQ.2.2 with ⟨hfar, _⟩ | ⟨_, hJ, hmax, hp, hmin, hr⟩
      · obtain ⟨y, hy, hdy⟩ := hnear
        exact ((hfar y hy).not_gt hdy).elim
      obtain ⟨J₁, hcard₁, hJ₁⟩ := exists_singleton_admissible (by omega) hloc hρ ht' hQ.2.1 hnear
      have hne : Q.parents.Nonempty := Finset.card_pos.mp (by
        have h := hmax J₁ hJ₁
        omega)
      have hs (i : Q.parents) : Q.ball.center ∈ frontier i.val.ball :=
        mem_iInter₂.mp hp.2 i i.property
      have hangle {B D : LBall d} (hB : B ∈ U) (hD : D ∈ U) (hBD : B ≠ D)
          {p q : Vec d} (hp : p ∈ frontier B.ball) (hq : q ∈ frontier D.ball)
          (hclose : vecEuclideanNorm (p - q) ≤ 3 * gHole S * min B.radius D.radius) :
          |vecDot (radialDir B.center p) (radialDir D.center q)| ≤ 5 * gHole S :=
        near_normal_dot_of_earlier_births hd hH hL hA ht ht' hsep hm hg.le hsmall
          hinj hprevious hB hD hBD hp hq hclose
      have hpair : Pairwise fun i j : Q.parents =>
          |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤
            5 * gHole S := by
        intro i j hij
        apply hangle (hJ.2.1 i.property) (hJ.2.1 j.property) (Subtype.val_injective.ne hij) (hs i) (hs j)
        rw [sub_self, vecEuclideanNorm_zero_vec]
        exact mul_nonneg (mul_nonneg (by norm_num) hg.le)
          (le_min (hpos i (hJ.2.1 i.property)).le (hpos j (hJ.2.1 j.property)).le)
      obtain ⟨q, hq, hqnear⟩ := hJ.2.2
      refine ⟨hne, disjoint_extra_spheres hρ hpos hloc hne hJ.2.1 hp ((hmin q hq).trans_lt hqnear)
        hmax hr hg hgsmall hJ.1 (hgap Q hQ) hpair ?_, hpair⟩
      intro B hB hBJ x hx hxd j
      have hj : j.val ∈ U := hJ.2.1 j.property
      apply hangle hj hB (fun he => hBJ (he ▸ j.property)) (hs j) hx
      rw [vecEuclideanNorm_sub_comm Q.ball.center]
      have hrmin : Q.ball.radius ≤ gHole S * min j.val.radius B.radius := by
        rw [mul_min_of_nonneg _ _ hg.le]
        exact le_min (hgap Q hQ _ hj) (hgap Q hQ _ hB)
      linarith only [hxd, hrmin]
    refine ⟨?_, hinfo⟩
    by_cases hsub : eBall c.center (t * c.radius) ⊆ ballsUnion U
    · exact Or.inl hsub
    obtain ⟨Q, hQ⟩ := exists_outcome_of_not_swallowed (by omega) hρ ht' hloc hsub
    refine Or.inr ⟨Q, hQ, fun Q' hQ' => ?_⟩
    rcases hQ.2.2 with ⟨hf, hroot⟩ | ⟨hn', _⟩
    · rcases hQ'.2.2 with ⟨_, hroot'⟩ | ⟨⟨y, hy, hy'⟩, _⟩
      · exact hroot'.trans hroot.symm
      · exact ((hf y hy).not_gt hy').elim
    · exact same_outcome_of_excluded_spheres hρ hpos hg hgsmall (hgap Q hQ) hQ hQ'
        (hinfo Q hQ hn') hn'

/-- **`p.fixed`, uniqueness of `J` and `p`** (Section 7): for each member either
case (i) holds and nothing is permitted, or exactly one ball with its parents is permitted. -/
theorem insertion_outcome_existsUnique (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t => ∀ c ∈ L,
      eBall c.center (t * c.radius) ⊆ ballsUnion (higherRetained t L c.label.generation) ∨
        ∃! Q : Retained d,
          IsInsertionOutcome t (higherRetained t L c.label.generation) c Q := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht' c hc
  exact (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).1

end IsotropicDrift.Construction
