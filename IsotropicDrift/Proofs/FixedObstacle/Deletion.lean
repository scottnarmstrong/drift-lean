/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Foundations.GeomGram.Basic
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Exclusion
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.UniqueBirth
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-!
# Deletion of connected components of a fixed obstacle
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem center_mem_openBall {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [sub_self, vecEuclideanNorm_zero_vec]

theorem isPreconnected_eBall {z : Vec d} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (eBall z r) := by
  have hEq : eBall z r = PDE.euclideanBall z r :=
    Set.ext fun _ => (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  rw [hEq]
  exact (PDE.convex_euclideanBall z r).isPreconnected

theorem isOpen_sUnion_components {K : Set (Vec d)} (hK : IsOpen K)
    {𝒞 : Set (Set (Vec d))} (h𝒞 : 𝒞 ⊆ components K) : IsOpen (⋃₀ 𝒞) := by
  apply isOpen_sUnion
  intro D hD
  obtain ⟨x, _, rfl⟩ := h𝒞 hD
  exact hK.connectedComponentIn

theorem subset_sUnion_components_or_disjoint {K V : Set (Vec d)} (hV : IsPreconnected V)
    (hVK : V ⊆ K) {𝒞 : Set (Set (Vec d))} (h𝒞 : 𝒞 ⊆ components K) :
    V ⊆ ⋃₀ 𝒞 ∨ Disjoint V (⋃₀ 𝒞) := by
  by_cases h : Disjoint V (⋃₀ 𝒞)
  · exact Or.inr h
  · obtain ⟨x, hx, hxC⟩ := not_disjoint_iff_nonempty_inter.mp h
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hxC
    obtain ⟨z, _, rfl⟩ := h𝒞 hD
    have he := connectedComponentIn_eq hxD
    exact Or.inl ((hV.subset_connectedComponentIn hx hVK).trans (he ▸ subset_sUnion_of_mem hD))

private theorem ball_subset_union {Bs : Set (LBall d)} {B : LBall d} (hB : B ∈ Bs) :
    B.ball ⊆ ballsUnion Bs := fun _ hx => mem_ballsUnion.mpr ⟨B, hB, hx⟩

private theorem union_delete {Bs : Set (LBall d)} {K D : Set (Vec d)}
    (hsub : ballsUnion Bs ⊆ K) (hpos : ∀ B ∈ Bs, 0 < B.radius)
    {𝒞 : Set (Set (Vec d))} (hC : 𝒞 ⊆ components K) (hD : D = ⋃₀ 𝒞) :
    ballsUnion {B ∈ Bs | ¬ B.ball ⊆ D} = ballsUnion Bs \ D := by
  subst D
  ext x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
    refine ⟨mem_ballsUnion.mpr ⟨B, hB.1, hxB⟩, ?_⟩
    rcases subset_sUnion_components_or_disjoint (isPreconnected_eBall (hpos B hB.1))
        ((ball_subset_union hB.1).trans hsub) hC with h | h
    · exact (hB.2 h).elim
    · exact fun hxD => Set.disjoint_left.mp h hxB hxD
  · rintro ⟨hx, hxD⟩
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
    exact mem_ballsUnion.mpr ⟨B, ⟨hB, fun h => hxD (h hxB)⟩, hxB⟩

private theorem frontier_delete_subset {U U' D : Set (Vec d)} (hU : IsOpen U)
    (hU' : IsOpen U') (hD : IsOpen D) (he : U' = U \ D) :
    frontier U' ⊆ frontier U := by
  rw [frontier, hU'.interior_eq, frontier, hU.interior_eq]
  rintro p ⟨hp, hpU'⟩
  have hsub : U' ⊆ U := he.symm ▸ sdiff_subset
  refine ⟨closure_mono hsub hp, fun hpU => ?_⟩
  have hpD : p ∈ D := by
    by_contra h
    exact hpU' (he.symm ▸ ⟨hpU, h⟩)
  obtain ⟨x, hxD, hxU'⟩ := (mem_closure_iff.mp hp) D hD hpD
  exact (show x ∈ U \ D from he ▸ hxU').2 hxD

private theorem stratum_delete_eq {U U' : Set (LBall d)} {D : Set (Vec d)}
    (hD : IsOpen D) (he : ballsUnion U' = ballsUnion U \ D)
    {J : Finset (LBall d)} (hJ : (↑J : Set (LBall d)) ⊆ U') (hJne : J.Nonempty) :
    sphereStratum (ballsUnion U') J = sphereStratum (ballsUnion U) J := by
  have hfront := frontier_delete_subset (isOpen_ballsUnion U) (isOpen_ballsUnion U') hD he
  refine Subset.antisymm (fun _ h => ⟨hfront h.1, h.2⟩) ?_
  intro q hq
  obtain ⟨B, hB⟩ := hJne
  have hqB := mem_iInter₂.mp hq.2 B hB
  have hqout := mem_frontier_outside (isOpen_ballsUnion U) hq.1
  refine ⟨mem_frontier_of_mem_frontier_ball (hJ hB) hqB (fun h => hqout ?_), hq.2⟩
  exact (show q ∈ ballsUnion U \ D from he ▸ h).1

private theorem outcomes_persist_after_deletion {c : LBall d} {Q : Retained d}
    {t : ℝ} {U : Set (LBall d)} {K D : Set (Vec d)} {𝒞 : Set (Set (Vec d))}
    (hC : 𝒞 ⊆ components K) (hD : D = ⋃₀ 𝒞) (hDo : IsOpen D)
    (hK : ballsUnion U ⊆ K) (hQK : Q.ball.ball ⊆ K)
    (hρ : 0 < c.radius) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50) (hd : 3 ≤ d)
    (hpos : ∀ B ∈ U, 0 < B.radius)
    (hloc : LocallyFinite fun B : U => B.val.ball)
    (ho : IsInsertionOutcome t U c Q) (hkeep : ¬ eBall c.center (t * c.radius) ⊆ D)
    (hdata : (∃ y ∈ ballsUnion U, vecEuclideanNorm (c.center - y) < 6 * c.radius) →
      Q.parents.Nonempty ∧
        ∀ B ∈ U, B ∉ Q.parents →
          Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius))) :
    IsInsertionOutcome t {B ∈ U | ¬ B.ball ⊆ D} c Q := by
  let U' := {B ∈ U | ¬ B.ball ⊆ D}
  have he : ballsUnion U' = ballsUnion U \ D := union_delete hK hpos hC hD
  have hsub : U' ⊆ U := fun _ h => h.1
  have hU' : ballsUnion U' ⊆ ballsUnion U := he.symm ▸ sdiff_subset
  refine ⟨ho.1, fun h => ho.2.1 (h.trans hU'), ?_⟩
  rcases ho.2.2 with ⟨hfar, hr⟩ | ⟨hnear, hJ, hmax, hp, hmin, hr⟩
  · exact Or.inl ⟨fun y hy => hfar y (hU' hy), hr⟩
  have hR : 0 < Q.ball.radius := by rw [hr]; positivity
  have hcover := (outcome_bounds hd hρ ht ht' ho).2.2.2
  have hQdis : Disjoint Q.ball.ball D := by
    rw [hD]
    rcases subset_sUnion_components_or_disjoint (isPreconnected_eBall hR) hQK hC with h | h
    · exact (hkeep (hcover.trans (hD.symm ▸ h))).elim
    · exact h
  obtain ⟨hne, hex⟩ := hdata hnear
  have hJ' : (↑Q.parents : Set (LBall d)) ⊆ U' := by
    intro B hB
    refine ⟨hJ.2.1 hB, fun hBD => ?_⟩
    have hpB := mem_iInter₂.mp hp.2 B hB
    have hpop : IsOpen Q.ball.ball := isOpen_eBall _ _
    obtain ⟨x, hxQ, hxB⟩ := (mem_closure_iff.mp (frontier_subset_closure hpB))
      Q.ball.ball hpop (center_mem_openBall hR)
    exact Set.disjoint_left.mp hQdis hxQ (hBD hxB)
  have hstr := stratum_delete_eq hDo he hJ' hne
  have hnear' : ∃ y ∈ ballsUnion U', vecEuclideanNorm (c.center - y) < 6 * c.radius := by
    by_cases hc : c.center ∈ ballsUnion U
    · have htc : 0 < t := by linarith only [ht]
      have hxc : c.center ∈ Q.ball.ball := hcover (center_mem_openBall (mul_pos htc hρ))
      refine ⟨c.center, he.symm ▸ ⟨hc, fun hcD => Set.disjoint_left.mp hQdis hxc hcD⟩, ?_⟩
      rw [sub_self, vecEuclideanNorm_zero_vec]
      positivity
    · obtain ⟨y, hy, hdy⟩ := hnear
      let W := eBall c.center (6 * c.radius)
      have hWpos : 0 < 6 * c.radius := by positivity
      have hyW : y ∈ W := by
        change vecEuclideanNorm (y - c.center) < _
        rwa [vecEuclideanNorm_sub_comm y]
      obtain ⟨q, hqW, hq⟩ := exists_frontier_of_crossing (isPreconnected_eBall hWpos)
        (isOpen_ballsUnion U) ⟨y, hyW, hy⟩ ⟨c.center, center_mem_openBall hWpos, hc⟩
      obtain ⟨B, hB, hqB⟩ := exists_ball_of_mem_frontier hloc hq
      have hqW' : q ∈ eBall Q.ball.center (3 * Q.ball.radius) := by
        have ⟨z, hz, hdz⟩ := hJ.2.2
        have hclose := (hmin z hz).trans_lt hdz
        have hpath := norm_sub_le_path q c.center Q.ball.center
        rw [vecEuclideanNorm_sub_comm c.center Q.ball.center] at hpath
        change vecEuclideanNorm (q - Q.ball.center) < _
        rw [hr, add_mul]
        have hn : (0 : ℝ) ≤ 12 ^ Q.parents.card * c.radius := by positivity
        linarith only [hpath, hclose, show vecEuclideanNorm (q - c.center) < 6 * c.radius from hqW,
          hn, hρ]
      have hBJ : B ∈ Q.parents := by
        by_contra h
        exact Set.disjoint_left.mp (hex B hB h) hqB hqW'
      obtain ⟨x, hxW, hxB⟩ := (mem_closure_iff.mp (frontier_subset_closure hqB))
        W (isOpen_eBall _ _) hqW
      exact ⟨x, mem_ballsUnion.mpr ⟨B, hJ' hBJ, hxB⟩, vecEuclideanNorm_sub_comm _ _ ▸ hxW⟩
  have hmax' (J : Finset (LBall d)) (hj : IsAdmissibleStratum U' c.center c.radius J) :
      J.card ≤ Q.parents.card := by
    obtain ⟨hcard, hj', p, hp', hdist⟩ := hj
    have hf := frontier_delete_subset (isOpen_ballsUnion U) (isOpen_ballsUnion U') hDo he
    exact hmax J ⟨hcard, hj'.trans hsub, p, ⟨hf hp'.1, hp'.2⟩, hdist⟩
  have hqual : IsAdmissibleStratum U' c.center c.radius Q.parents := by
    obtain ⟨z, hz, hdz⟩ := hJ.2.2
    exact ⟨hJ.1, hJ', z, hstr.symm ▸ hz, hdz⟩
  refine Or.inr ⟨hnear', hqual, hmax', hstr.symm ▸ hp, ?_, hr⟩
  exact fun q hq => hmin q (hstr ▸ hq)

/-- **`p.fixed`(d)** (Section 7): deleting the members swallowed by a union `𝒟` of components
retains exactly the balls not contained in `𝒟`. -/
theorem fixed_delete_components (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t => ∀ 𝒞 ⊆ components (fixedObstacle t L),
      obstacleBalls t {c ∈ L | ¬ eBall c.center (t * c.radius) ⊆ ⋃₀ 𝒞} =
        {B ∈ obstacleBalls t L | ¬ B.ball ⊆ ⋃₀ 𝒞} := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht' 𝒞 hC
  let D := ⋃₀ 𝒞
  let L' := {c ∈ L | ¬ eBall c.center (t * c.radius) ⊆ D}
  have hDo : IsOpen D := isOpen_sUnion_components (isOpen_ballsUnion _) hC
  have hL' : IsRescaledList H A L' := ⟨hL.1.mono (fun _ hc => hc.1), fun c hc => hL.2 c hc.1⟩
  have gen := list_generation_le hH hL
  have gen' := list_generation_le hH hL'
  have hinj := retained_label_injOn hd hH hL hA ht ht' hsep hm hg hgs
  have hafter (k : ℕ) : higherRetained t L' k =
      {B ∈ higherRetained t L k | ¬ B.ball ⊆ D} := by
    suffices same : ∀ (m : ℕ) (c : LBall d), c ∈ L → n - c.label.generation = m →
        ∀ Q : Retained d, Q.ball.label = c.label →
          (Q ∈ retained t L' ↔ Q ∈ retained t L ∧ ¬ Q.ball.ball ⊆ D) by
      ext B
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hgen⟩
        obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L' n gen' Q).mp hQ
        obtain ⟨h, hD⟩ := (same _ c hc.1 rfl Q ho.1).mp hQ
        exact ⟨⟨⟨Q, h, rfl⟩, hgen⟩, hD⟩
      · rintro ⟨⟨⟨Q, hQ, rfl⟩, hgen⟩, hD⟩
        obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n gen Q).mp hQ
        exact ⟨⟨Q, (same _ c hc rfl Q ho.1).mpr ⟨hQ, hD⟩, rfl⟩, hgen⟩
    intro m c hc hgen
    induction m using Nat.strong_induction_on generalizing c with
    | h m ih =>
      let U := higherRetained t L c.label.generation
      have hu : higherRetained t L' c.label.generation = {B ∈ U | ¬ B.ball ⊆ D} := by
        ext B
        constructor
        · rintro ⟨⟨Q, hQ, rfl⟩, hk⟩
          obtain ⟨a, ha, ho⟩ := (mem_retained_iff t L' n gen' Q).mp hQ
          have hag := gen' a ha
          rw [ho.1] at hk
          obtain ⟨hq, hqD⟩ := (ih _ (by omega) a ha.1 rfl Q ho.1).mp hQ
          exact ⟨⟨⟨Q, hq, rfl⟩, ho.1.symm ▸ hk⟩, hqD⟩
        · rintro ⟨⟨⟨Q, hQ, rfl⟩, hk⟩, hD⟩
          obtain ⟨a, ha, ho⟩ := (mem_retained_iff t L n gen Q).mp hQ
          have hag := gen a ha
          rw [ho.1] at hk
          exact ⟨⟨Q, (ih _ (by omega) a ha rfl Q ho.1).mpr ⟨hQ, hD⟩, rfl⟩, ho.1.symm ▸ hk⟩
      have hUK : ballsUnion U ⊆ fixedObstacle t L := by
        intro x hx
        obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
        exact mem_ballsUnion.mpr ⟨B, hB.1, hxB⟩
      have hpos : ∀ B ∈ U, 0 < B.radius := fun B hB =>
        retained_member_pos hd hH hL ht ht' hB.1
      have hloc := locallyFinite_retained_of_injOn hd hH hL hA ht ht'
        (show U ⊆ obstacleBalls t L from fun _ h => h.1) (by
          rintro _ ⟨⟨P, hP, rfl⟩, _⟩ _ ⟨⟨Q, hQ, rfl⟩, _⟩ he
          exact congrArg Retained.ball (hinj hP hQ he))
      have hUdiff : ballsUnion (higherRetained t L' c.label.generation) = ballsUnion U \ D := by
        rw [hu]
        exact union_delete hUK hpos hC rfl
      have hρ := list_radius_pos hH hL hc
      have hnompos : 0 < t * c.radius := mul_pos (by linarith only [ht]) hρ
      have persists {P : Retained d} (hP : IsInsertionOutcome t U c P)
          (hkeep : c ∈ L') : IsInsertionOutcome t (higherRetained t L' c.label.generation) c P := by
        have hPrem := (mem_retained_iff t L n gen P).mpr ⟨c, hc, hP⟩
        rw [hu]
        exact outcomes_persist_after_deletion hC rfl hDo hUK
          (ball_subset_union (show P.ball ∈ obstacleBalls t L from ⟨P, hPrem, rfl⟩))
          hρ ht ht' hd hpos hloc hP hkeep.2 (fun hnear =>
            let h := (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 P hP hnear
            ⟨h.1, h.2.1⟩)
      intro Q hl
      constructor
      · intro hQ
        obtain ⟨b, hb, hQ'⟩ := (mem_retained_iff t L' n gen' Q).mp hQ
        have hbc := hL.1 hb.1 hc (hQ'.1.symm.trans hl)
        subst b
        rcases (fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).1 with hsub | hex
        · apply (hQ'.2.1 _).elim
          rw [hUdiff]
          rcases subset_sUnion_components_or_disjoint (isPreconnected_eBall hnompos)
            (hsub.trans hUK) hC with h | h
          · exact (hb.2 h).elim
          · exact fun x hx => ⟨hsub hx, fun hxD => Set.disjoint_left.mp h hx hxD⟩
        · obtain ⟨P, hP, _⟩ := hex
          have hP' := persists hP hb
          rcases (fixed_insertion_geometry hd hH hL' hA ht ht' hsep hm hg hgs c hb).1 with hbad | he'
          · exact (hP'.2.1 hbad).elim
          · obtain ⟨F, _, hF⟩ := he'
            have hQP := (hF Q hQ').trans (hF P hP').symm
            subst Q
            exact ⟨(mem_retained_iff t L n gen P).mpr ⟨c, hc, hP⟩,
              fun h => hb.2 ((outcome_bounds hd hρ ht ht' hP).2.2.2.trans h)⟩
      · rintro ⟨hQ, hQD⟩
        obtain ⟨a, ha, hQ'⟩ := (mem_retained_iff t L n gen Q).mp hQ
        have hac := hL.1 ha hc (hQ'.1.symm.trans hl)
        subst a
        have hQK := ball_subset_union (show Q.ball ∈ obstacleBalls t L from ⟨Q, hQ, rfl⟩)
        have hR := retained_member_pos hd hH hL ht ht' (show Q.ball ∈ obstacleBalls t L from ⟨Q, hQ, rfl⟩)
        have hc' : c ∈ L' := by
          refine ⟨hc, fun h => ?_⟩
          rcases subset_sUnion_components_or_disjoint (isPreconnected_eBall hR) hQK hC with hh | hh
          · exact hQD hh
          · exact Set.disjoint_left.mp hh ((outcome_bounds hd hρ ht ht' hQ').2.2.2
              (center_mem_openBall hnompos)) (h (center_mem_openBall hnompos))
        exact (mem_retained_iff t L' n gen' Q).mpr ⟨c, hc', persists hQ' hc'⟩
  ext B
  have hg0 {L₀ : Set (LBall d)} (hL₀ : IsRescaledList H A L₀) (hB : B ∈ obstacleBalls t L₀) :
      0 < B.label.generation := by
    have hb := (retained_member_bounds hd hH hL₀ hA ht ht' hB).1
    have hh := (hH.1.1 _ hb).2.1
    omega
  constructor
  · intro hB
    have hh : B ∈ higherRetained t L' 0 := ⟨hB, hg0 hL' hB⟩
    have hp : B ∈ {B ∈ higherRetained t L 0 | ¬ B.ball ⊆ D} := hafter 0 ▸ hh
    exact ⟨hp.1.1, hp.2⟩
  · rintro ⟨hB, hD⟩
    have hh : B ∈ {B ∈ higherRetained t L 0 | ¬ B.ball ⊆ D} := ⟨⟨hB, hg0 hL hB⟩, hD⟩
    exact (show B ∈ higherRetained t L' 0 from (hafter 0).symm ▸ hh).1

end IsotropicDrift.Construction
