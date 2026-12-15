/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Holes
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Foundations.UpdatePartition.OldRoots

/-!
# The cutoffs `λ_i`, `Π`, `η_z` and the index sets of two agreeing hierarchies (Section 11)

The root balls of the old obstacle, the annular cutoffs and the partition `η_z` at a point are
determined by the labels with centres near that point: within `20 r_n` for the annular objects
and within `2 S + 8 r_n` for `η_z` at substep scale `S`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Two finite products over sets agree if the factors different from `1` are the same. -/
theorem subLoc_finprod_mem_congr {ι : Type*} {A A' : Set ι} {f g : ι → ℝ}
    (h1 : ∀ j ∈ A, f j ≠ 1 → j ∈ A' ∧ g j = f j)
    (h2 : ∀ j ∈ A', g j ≠ 1 → j ∈ A ∧ f j = g j) :
    ∏ᶠ j ∈ A, f j = ∏ᶠ j ∈ A', g j := by
  classical
  rw [finprod_mem_def, finprod_mem_def]
  refine finprod_congr fun j => ?_
  by_cases hf : j ∈ A ∧ f j ≠ 1
  · obtain ⟨hj, hg⟩ := h1 j hf.1 hf.2
    rw [mulIndicator_of_mem hf.1, mulIndicator_of_mem hj, hg]
  by_cases hg : j ∈ A' ∧ g j ≠ 1
  · obtain ⟨hj, hfg⟩ := h2 j hg.1 hg.2
    rw [mulIndicator_of_mem hj, mulIndicator_of_mem hg.1, hfg]
  have e1 : A.mulIndicator f j = 1 := by
    by_cases hj : j ∈ A
    · rw [mulIndicator_of_mem hj]
      exact not_not.mp fun h => hf ⟨hj, h⟩
    · exact mulIndicator_of_notMem hj f
  have e2 : A'.mulIndicator g j = 1 := by
    by_cases hj : j ∈ A'
    · rw [mulIndicator_of_mem hj]
      exact not_not.mp fun h => hg ⟨hj, h⟩
    · exact mulIndicator_of_notMem hj g
  rw [e1, e2]

/-- Two quotient distances which agree after truncation at `σ` give the same ramp on `[a, b]`,
`a < b ≤ σ`. -/
theorem subLoc_ramp_congr_min {a b σ t t' : ℝ} (hab : a < b) (hb : b ≤ σ)
    (h : min t σ = min t' σ) : ramp a b t = ramp a b t' := by
  have key (u : ℝ) : ramp a b u = ramp a b (min u σ) := by
    rcases le_total u σ with hu | hu
    · rw [min_eq_left hu]
    · rw [min_eq_right hu]
      have h0 : ∀ v : ℝ, b ≤ v → ramp a b v = 0 := by
        intro v hv
        unfold ramp
        have : (b - v) / (b - a) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [hv]) (by linarith only [hab])
        exact max_eq_left ((min_le_right _ _).trans this)
      rw [h0 u (hb.trans hu), h0 σ hb]
  rw [key t, key t', h]

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ}

include F

/-- **Locality of the truncated quotient distance** (`l.quotient`(c)) for two centred lists of
balls `(x_β, ρ_β)` over subfamilies of two agreeing hierarchies. -/
theorem quot_trunc_eq {H H' : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {G G' : Set (Label d)} (hG : G ⊆ H) (hG' : G' ⊆ H')
    {A : ℝ} {ρ : Label d → ℝ} (hA1 : 1 ≤ A) (hA2 : A ≤ 2 * cRad d * cAttach d)
    (hlo : ∀ β : Label d, 0 < β.radius → β.radius ≤ ρ β)
    (hhi : ∀ β : Label d, 0 < β.radius → ρ β ≤ A * β.radius)
    {σ R : ℝ} (hσ : 0 < σ) (hR : ∀ β ∈ H, ρ β ≤ R) (hR' : ∀ β ∈ H', ρ β ≤ R)
    (hRσ : R ≤ σ / 10) (x y : Vec d)
    (hagree : ∀ β : Label d, vecEuclideanNorm (β.center - x) ≤ 2 * σ + R → (β ∈ G ↔ β ∈ G')) :
    min (quotientDistBalls ((fun β : Label d => (β.center, ρ β)) '' G) x y) σ =
      min (quotientDistBalls ((fun β : Label d => (β.center, ρ β)) '' G') x y) σ := by
  let L (J : Set (Label d)) : Set (LBall d) :=
    (fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' J
  have hballs (J : Set (Label d)) :
      ballsOfList (L J) = (fun β : Label d => (β.center, ρ β)) '' J := by
    unfold ballsOfList L
    rw [image_image]
  have hres {J J₀ : Set (Label d)} (hJ : IsAdmissibleHierarchy p.S n J) (h : J₀ ⊆ J) :
      IsRescaledList J A (L J₀) := by
    constructor
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
      cases he
      rfl
    · rintro _ ⟨a, ha, rfl⟩
      have hp := F.label_radius_pos hJ (h ha)
      refine ⟨h ha, hlo a hp, hhi a hp, ?_⟩
      change vecEuclideanNorm (a.center - a.center) ≤ _
      rw [subLoc_norm_self]
      exact mul_nonneg (zero_le_one.trans hA1) hp.le
  have hmeet : meetingRadius (ballsOfList (L G)) (closedEBall x (2 * σ)) ≤
      ENNReal.ofReal (σ / 10) := by
    rw [hballs]
    refine iSup₂_le fun B hB => iSup_le fun _ => ?_
    obtain ⟨β, hβ, rfl⟩ := hB
    exact ENNReal.ofReal_le_ofReal ((hR β (hG hβ)).trans hRσ)
  have hlab : {B ∈ ballsOfList (L G) | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} =
      {B ∈ ballsOfList (L G') | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} := by
    have key (β : Label d) (hβ : β ∈ G ∨ β ∈ G')
        (hm : (closedEBall β.center (ρ β) ∩ closedEBall x (2 * σ)).Nonempty) :
        (β ∈ G ↔ β ∈ G') := by
      obtain ⟨z, hz1, hz2⟩ := hm
      have hsmall : ρ β ≤ R := by
        rcases hβ with hβ | hβ
        · exact hR β (hG hβ)
        · exact hR' β (hG' hβ)
      have h1 : vecEuclideanNorm (z - β.center) ≤ ρ β := hz1
      have h2 : vecEuclideanNorm (z - x) ≤ 2 * σ := hz2
      have htri := norm_sub_triangle β.center z x
      rw [vecEuclideanNorm_sub_comm β.center z] at htri
      exact hagree β (by linarith only [htri, h1, h2, hsmall])
    rw [hballs, hballs]
    ext B
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hm⟩
      exact ⟨⟨β, (key β (Or.inl hβ) hm).mp hβ, rfl⟩, hm⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hm⟩
      exact ⟨⟨β, (key β (Or.inr hβ) hm).mpr hβ, rfl⟩, hm⟩
  have hq := F.base.quot n H H' hH hH' A hA1 hA2 _ _ (hres hH hG) (hres hH' hG') σ hσ x hmeet
    hlab {y} {y} isClosed_singleton (singleton_nonempty _) isClosed_singleton
    (singleton_nonempty _) rfl
  rw [quotientDistSet_singleton, quotientDistSet_singleton, hballs, hballs,
    ← ENNReal.ofReal_min, ← ENNReal.ofReal_min] at hq
  exact (ENNReal.ofReal_eq_ofReal_iff (le_min (quotientDistBalls_nonneg _ _ _) hσ.le)
    (le_min (quotientDistBalls_nonneg _ _ _) hσ.le)).mp hq

/-- A retained ball of the old obstacle which is near a point is retained by every agreeing
hierarchy. -/
theorem mem_oldBalls_transfer {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {x : Vec d} {M s : ℝ}
    (hlab : SubLocLabels st.labels st'.labels x M) (hs : s + 2 * p.S.r n ≤ M) {i : Label d}
    (hi : i ∈ oldBalls p st.labels) (hm : (eBall i.center i.radius ∩ eBall x s).Nonempty) :
    i ∈ oldBalls p st'.labels := by
  have heq := F.oldMeeting_eq hH hH' (s := s) hlab hs
  obtain ⟨B, hB, rfl⟩ := hi
  have h : B ∈ ballsMeeting (eBall x s) (obstacleBalls 2.50 (nominalList st'.labels)) :=
    heq ▸ ⟨hB, hm⟩
  exact ⟨B, h.1, rfl⟩

/-- A retained ball of the old obstacle has positive radius. -/
theorem oldBalls_radius_pos {st : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    {i : Label d} (hi : i ∈ oldBalls p st.labels) : 0 < i.radius := by
  obtain ⟨B, hB, rfl⟩ := hi
  exact retained_member_pos F.dim hH (nominalList_isRescaledList hH.1) (by norm_num) le_rfl hB

/-- **The root balls of the old obstacle are local**: a root centred within `ρ` of `x` is a root
of every hierarchy which agrees within `ρ + 8 r_n` of `x`. -/
theorem mem_oldRoots_transfer {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {x : Vec d} {M ρ : ℝ}
    (hlab : SubLocLabels st.labels st'.labels x M) (hρ : ρ + 8 * p.S.r n ≤ M) {i : Label d}
    (hi : i ∈ oldRoots p st) (hix : vecEuclideanNorm (i.center - x) ≤ ρ) :
    i ∈ oldRoots p st' := by
  have hr := F.r_pos n
  obtain ⟨hipos, -, hir⟩ := F.rootRadius n st hH i hi
  have hi' : i ∈ oldBalls p st'.labels := by
    refine F.mem_oldBalls_transfer hH hH' (s := ρ + p.S.r n) hlab (by linarith only [hρ, hr])
      hi.1 ⟨i.center, subLoc_mem_eBall_self _ hipos, ?_⟩
    change vecEuclideanNorm (i.center - x) < ρ + p.S.r n
    linarith only [hix, hr]
  refine ⟨hi', fun β' hβ' hgen => Set.disjoint_left.mpr fun y hy hy' => ?_⟩
  have h1 : vecEuclideanNorm (y - i.center) < 2.4 * i.radius := hy
  have htri := norm_sub_triangle y i.center x
  have hy3 : y ∈ eBall x (ρ + 3 * p.S.r n) := by
    change vecEuclideanNorm (y - x) < ρ + 3 * p.S.r n
    linarith only [h1, htri, hix, hir, hr]
  have hβ : β' ∈ oldBalls p st.labels :=
    F.mem_oldBalls_transfer hH' hH (s := ρ + 3 * p.S.r n) hlab.symm
      (by linarith only [hρ, hr]) hβ' ⟨y, hy', hy3⟩
  exact Set.disjoint_left.mp (hi.2 β' hβ hgen) hy hy'

/-- **The annular ramp is local** (Section 11): `φ_i` at `y` is determined by the labels within
`20 r_n` of `y`. -/
theorem annularRamp_eq {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {y : Vec d}
    (hlab : SubLocLabels st.labels st'.labels y (20 * p.S.r n)) {i : Label d}
    (hipos : 0 < i.radius) (hir : i.radius ≤ p.S.r n) :
    annularRamp p st i y = annularRamp p st' i y := by
  have hr := F.r_pos n
  have h14 := F.fourteen_le_cRad
  have hCA := F.cRad_le_cAttach
  let G (J : Set (Label d)) (s : State d) : Set (Label d) :=
    {γ ∈ J | (⟨γ.center, 2.50 * γ.radius, γ.generation⟩ : Label d) ∈ oldRoots p s ∧
      γ.generation < i.generation}
  have hfam (s : State d) (hs : IsAdmissibleHierarchy p.S n s.labels) :
      {q | ∃ j ∈ oldRoots p s, j.generation < i.generation ∧ q = (j.center, 1.62 * j.radius)} =
        (fun β : Label d => (β.center, 1.62 * (2.50 * β.radius))) '' G s.labels s := by
    ext q
    constructor
    · rintro ⟨j, hj, hgen, rfl⟩
      obtain ⟨γ, hγ, rfl⟩ := F.rootDil n s hs hj
      exact ⟨γ, ⟨hγ, hj, hgen⟩, rfl⟩
    · rintro ⟨γ, ⟨_, hroot, hgen⟩, rfl⟩
      exact ⟨_, hroot, hgen, rfl⟩
  have hsmall (J : Set (Label d)) (hJ : IsAdmissibleHierarchy p.S n J) (β : Label d)
      (hβ : β ∈ J) : 1.62 * (2.50 * β.radius) ≤ 0.4 * p.S.r n := by
    have h := F.fourteen_label_radius_le hJ hβ
    linarith only [h, hr]
  have hq := F.quot_trunc_eq hH hH' (G := G st.labels st) (G' := G st'.labels st')
    (fun _ h => h.1) (fun _ h => h.1) (A := 1.62 * 2.50)
    (ρ := fun β => 1.62 * (2.50 * β.radius)) (by norm_num) (by
      have h1 := mul_le_mul_of_nonneg_left (h14.trans hCA) (show 0 ≤ 2 * cRad d by
        linarith only [h14])
      linarith only [h1, h14])
    (fun β hβ => by linarith only [hβ]) (fun β _ => (mul_assoc _ _ _).symm.le)
    (σ := 4 * p.S.r n) (R := 0.4 * p.S.r n) (by positivity)
    (hsmall _ hH) (hsmall _ hH') (by linarith only [hr]) y i.center (fun β hβ => by
      have hβM : vecEuclideanNorm (β.center - y) ≤ 20 * p.S.r n := by
        linarith only [hβ, hr]
      have hiff := hlab β hβM
      constructor
      · rintro ⟨hm, hroot, hgen⟩
        exact ⟨hiff.mp hm, F.mem_oldRoots_transfer hH hH' (ρ := 9 * p.S.r n) hlab
          (by linarith only [hr]) hroot (hβ.trans (by linarith only [hr])), hgen⟩
      · rintro ⟨hm, hroot, hgen⟩
        exact ⟨hiff.mpr hm, F.mem_oldRoots_transfer hH' hH (ρ := 9 * p.S.r n) hlab.symm
          (by linarith only [hr]) hroot (hβ.trans (by linarith only [hr])), hgen⟩)
  unfold annularRamp
  rw [hfam st hH, hfam st' hH']
  exact subLoc_ramp_congr_min (by linarith only [hipos]) (by linarith only [hir, hr]) hq

/-- A root whose annular ramp is nonzero at `y` is centred near `y`. -/
theorem root_near_of_annularRamp_ne {st : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    {j : Label d} (hj : j ∈ oldRoots p st) {y : Vec d} (h : annularRamp p st j y ≠ 0) :
    vecEuclideanNorm (j.center - y) ≤ 1.39 * p.S.r n := by
  obtain ⟨hpos, -, hr⟩ := F.rootRadius n st hH j hj
  have hsupp := ((F.geom n st hH).root j hj).2.2
  have hy := hsupp (subset_tsupport _ h)
  have h1 : vecEuclideanNorm (y - j.center) < 1.39 * j.radius := hy
  rw [vecEuclideanNorm_sub_comm] at h1
  linarith only [h1, hr]

/-- **`λ_i` is local** (Section 11): determined at `y` by the labels within `40 r_n` of `y`. -/
theorem lamAnn_eq {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {y : Vec d}
    (hlab : SubLocLabels st.labels st'.labels y (40 * p.S.r n)) {i : Label d}
    (hipos : 0 < i.radius) (hir : i.radius ≤ p.S.r n) :
    lamAnn p st i y = lamAnn p st' i y := by
  have hr := F.r_pos n
  have h20 : SubLocLabels st.labels st'.labels y (20 * p.S.r n) :=
    hlab.mono (by linarith only [hr])
  unfold lamAnn
  rw [F.annularRamp_eq hH hH' h20 hipos hir]
  congr 1
  have conv (s : State d) :
      (∏ᶠ (j ∈ oldRoots p s) (_ : i.generation < j.generation), (1 - annularRamp p s j y)) =
        ∏ᶠ j ∈ {j ∈ oldRoots p s | i.generation < j.generation},
          (1 - annularRamp p s j y) := by
    refine finprod_congr fun j => ?_
    classical
    rw [finprod_eq_if, finprod_eq_if, finprod_eq_if]
    by_cases h1 : j ∈ oldRoots p s <;> by_cases h2 : i.generation < j.generation <;>
      simp only [h1, h2, mem_ofPred_eq, and_self, and_true, and_false, ite_true, ite_false]
  rw [conv, conv]
  have key {s s' : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
      (hs' : IsAdmissibleHierarchy p.S n s'.labels)
      (hl : SubLocLabels s.labels s'.labels y (40 * p.S.r n)) :
      ∀ j ∈ {j ∈ oldRoots p s | i.generation < j.generation}, 1 - annularRamp p s j y ≠ 1 →
        j ∈ {j ∈ oldRoots p s' | i.generation < j.generation} ∧
          1 - annularRamp p s' j y = 1 - annularRamp p s j y := by
    intro j hj hne
    have h0 : annularRamp p s j y ≠ 0 := fun h => hne (by rw [h, sub_zero])
    have hnear := F.root_near_of_annularRamp_ne hs hj.1 h0
    have hj' : j ∈ oldRoots p s' := F.mem_oldRoots_transfer hs hs' (ρ := 1.39 * p.S.r n) hl
      (by linarith only [hr]) hj.1 hnear
    obtain ⟨hjpos, -, hjr⟩ := F.rootRadius n s hs j hj.1
    refine ⟨⟨hj', hj.2⟩, ?_⟩
    rw [F.annularRamp_eq hs hs' (hl.mono (by linarith only [hr])) hjpos hjr]
  exact subLoc_finprod_mem_congr (key hH hH' hlab) (key hH' hH hlab.symm)

/-- **`Π` is local** (Section 11). -/
theorem piAnn_eq {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {y : Vec d}
    (hlab : SubLocLabels st.labels st'.labels y (40 * p.S.r n)) :
    piAnn p st y = piAnn p st' y := by
  have hr := F.r_pos n
  unfold piAnn
  have key {s s' : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
      (hs' : IsAdmissibleHierarchy p.S n s'.labels)
      (hl : SubLocLabels s.labels s'.labels y (40 * p.S.r n)) :
      ∀ j ∈ oldRoots p s, 1 - annularRamp p s j y ≠ 1 →
        j ∈ oldRoots p s' ∧ 1 - annularRamp p s' j y = 1 - annularRamp p s j y := by
    intro j hj hne
    have h0 : annularRamp p s j y ≠ 0 := fun h => hne (by rw [h, sub_zero])
    have hnear := F.root_near_of_annularRamp_ne hs hj h0
    have hj' : j ∈ oldRoots p s' := F.mem_oldRoots_transfer hs hs' (ρ := 1.39 * p.S.r n) hl
      (by linarith only [hr]) hj hnear
    obtain ⟨hjpos, -, hjr⟩ := F.rootRadius n s hs j hj
    refine ⟨hj', ?_⟩
    rw [F.annularRamp_eq hs hs' (hl.mono (by linarith only [hr])) hjpos hjr]
  exact subLoc_finprod_mem_congr (key hH hH' hlab) (key hH' hH hlab.symm)

/-- The index set `I_z` (Section 11) is determined by the labels within `4 S + 8 r_n` of `z`. -/
theorem annIndex_eq {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {S : ℝ} {z : Fin d → ℤ} {M : ℝ}
    (hlab : SubLocLabels st.labels st'.labels (latticePoint z) M)
    (hM : 4 * S + 8 * p.S.r n ≤ M) : annIndex p st S z = annIndex p st' S z := by
  have key {s s' : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
      (hs' : IsAdmissibleHierarchy p.S n s'.labels)
      (hl : SubLocLabels s.labels s'.labels (latticePoint z) M) :
      annIndex p s S z ⊆ annIndex p s' S z := by
    rintro i ⟨hi, hsub⟩
    obtain ⟨hpos, -, -⟩ := F.rootRadius n s hs i hi
    have hc : i.center ∈ eBall (latticePoint z) (4 * S) :=
      hsub (subset_closure (subLoc_mem_eBall_self _ (by linarith only [hpos])))
    have hc' : vecEuclideanNorm (i.center - latticePoint z) < 4 * S := hc
    exact ⟨F.mem_oldRoots_transfer hs hs' (ρ := 4 * S) hl hM hi hc'.le, hsub⟩
  exact Subset.antisymm (key hH hH' hlab) (key hH' hH hlab.symm)

/-- **`η_z` is local** (Section 11): determined at `y` by the labels within `2 S + 8 r_n` of `y`. -/
theorem etaPart_eq {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {y : Vec d} {S : ℝ}
    (hS : 1000 * p.S.r n ≤ S)
    (hlab : SubLocLabels st.labels st'.labels y (2 * S + 8 * p.S.r n)) (z : Fin d → ℤ) :
    etaPart st S z y = etaPart st' S z y := by
  have hr := F.r_pos n
  have h14 := F.fourteen_le_cRad
  have hCA := F.cRad_le_cAttach
  have hSpos : 0 < S := by linarith only [hS, hr]
  have hd := F.dim
  have varpi (w : Fin d → ℤ) : varpiRamp st S w y = varpiRamp st' S w y := by
    have hfam (s : State d) :
        {q | ∃ β ∈ s.labels, q = (β.center, 4 * (cRad d * β.radius))} =
          (fun β : Label d => (β.center, 4 * (cRad d * β.radius))) '' s.labels := by
      ext q
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨β, hβ, rfl⟩
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨β, hβ, rfl⟩
    have hsmall (J : Set (Label d)) (hJ : IsAdmissibleHierarchy p.S n J) (β : Label d)
        (hβ : β ∈ J) : 4 * (cRad d * β.radius) ≤ 4 * p.S.r n := by
      have := F.cRad_radius_le hJ hβ
      linarith only [this]
    have hq := F.quot_trunc_eq hH hH' (G := st.labels) (G' := st'.labels) Subset.rfl
      Subset.rfl (A := 4 * cRad d) (ρ := fun β => 4 * (cRad d * β.radius))
      (by linarith only [h14]) (by
        have h2 : (2 : ℝ) ≤ cAttach d := by linarith only [h14, hCA]
        have h1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * cRad d by linarith only [h14])
        linarith only [h1])
      (fun β hβ => by
        have h1 : (1 : ℝ) ≤ 4 * cRad d := by linarith only [h14]
        have := le_mul_of_one_le_left hβ.le h1
        linarith only [this])
      (fun β _ => (mul_assoc _ _ _).symm.le) (σ := S) (R := 4 * p.S.r n) hSpos
      (hsmall _ hH) (hsmall _ hH') (by linarith only [hS, hr]) y (latticePoint w)
      (fun β hβ => hlab β (by linarith only [hβ, hr]))
    unfold varpiRamp
    rw [hfam, hfam]
    have hsq : (1 : ℝ) ≤ Real.sqrt d := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (by omega : 1 ≤ d)
    have hpow : (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * Real.sqrt d ≤ 1 := by
      have h3 : Real.sqrt d ≤ (3 : ℝ) ^ (⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ) := by
        rw [← Real.rpow_intCast]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (Int.le_ceil (Real.logb 3 (Real.sqrt d)))
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le one_pos hsq)] at this
      rw [zpow_neg, ← div_eq_inv_mul, div_le_one (by positivity)]
      exact h3
    have hb : Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S ≤ S := by
      rw [mul_comm (Real.sqrt d)]
      exact mul_le_of_le_one_left hSpos.le hpow
    have hpos : 0 < Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S :=
      mul_pos (mul_pos (lt_of_lt_of_le one_pos hsq) (by positivity)) hSpos
    refine subLoc_ramp_congr_min ?_ hb hq
    have h : 0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S =
        0.75 * (Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S) := by ring
    rw [h]
    linarith only [hpos]
  unfold etaPart
  rw [varpi z, finsum_congr varpi]

end SubLocScales

end IsotropicDrift.Construction

end
