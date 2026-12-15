/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.ComponentStep
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Deletion
import Mathlib.Topology.Connected.LocallyConnected
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-!
# Attached component bounds for the fixed-obstacle geometry

The reserve at a cut is three times the supremum of all radii below it.
It pays for every diameter added at the next generation (Section 7).

-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem exists_radius_reserve {Bs : Set (LBall d)} {M g : ℝ}
    (hM : ∀ B ∈ Bs, B.radius ≤ M) (hg : 0 ≤ g) (hg' : g ≤ 1 / 1000000)
    (hpos : ∀ B ∈ Bs, 0 < B.radius)
    (hgap : ∀ B ∈ Bs, ∀ C ∈ Bs, B.label.generation < C.label.generation → B.radius ≤ g * C.radius) :
    ∃ E : ℕ → ℝ, Monotone E ∧ (∀ k, 0 ≤ E k) ∧
      (∀ B ∈ Bs, ∀ k ≤ B.label.generation,
        E k ≤ B.radius / 10 ∧ E k ≤ 10 * Real.sqrt g * B.radius) ∧
      ∀ B ∈ Bs, ∀ k, B.label.generation = k → 2 * B.radius ≤ E (k + 1) - E k := by
  let radii (k : ℕ) : Set ℝ := insert 0 (LBall.radius '' {B ∈ Bs | B.label.generation < k})
  let E (k : ℕ) := 3 * sSup (radii k)
  have hne (k : ℕ) : (radii k).Nonempty := ⟨0, mem_insert _ _⟩
  have hbdd (k : ℕ) : BddAbove (radii k) := by
    refine ⟨max 0 M, ?_⟩
    rintro _ (rfl | ⟨B, hB, rfl⟩)
    · exact le_max_left _ _
    · exact (hM B hB.1).trans (le_max_right _ _)
  have hzero (k : ℕ) : 0 ≤ sSup (radii k) := le_csSup (hbdd k) (mem_insert _ _)
  have hle {B : LBall d} (hB : B ∈ Bs) {k : ℕ} (hk : k ≤ B.label.generation) :
      sSup (radii k) ≤ g * B.radius := by
    apply csSup_le (hne k)
    rintro _ (rfl | ⟨A, hA, rfl⟩)
    · exact mul_nonneg hg (hpos B hB).le
    · exact hgap A hA.1 B hB (hA.2.trans_le hk)
  refine ⟨E, ?_, fun k => mul_nonneg (by norm_num) (hzero k), ?_, ?_⟩
  · intro j k hjk
    apply mul_le_mul_of_nonneg_left (csSup_le_csSup (hbdd k) (hne j) ?_) (by norm_num)
    rintro _ (rfl | ⟨B, hB, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨B, ⟨hB.1, hB.2.trans_le hjk⟩, rfl⟩
  · intro B hB k hk
    have h := mul_le_mul_of_nonneg_left (hle hB hk) (by norm_num : (0 : ℝ) ≤ 3)
    have h₁ := mul_le_mul_of_nonneg_right hg' (hpos B hB).le
    have h₂ : g ≤ Real.sqrt g := by
      have hs : Real.sqrt g ≤ 1 := (Real.sqrt_le_sqrt (hg'.trans (by norm_num))).trans_eq Real.sqrt_one
      calc
        g = Real.sqrt g ^ 2 := (Real.sq_sqrt hg).symm
        _ ≤ _ := by rw [pow_two]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
    have h₃ := mul_le_mul_of_nonneg_right h₂ (hpos B hB).le
    change E k ≤ _ at h
    constructor <;> linarith only [h, h₁, h₃, mul_nonneg hg (hpos B hB).le]
  · intro B hB k hk
    have h₁ : B.radius ≤ sSup (radii (k + 1)) :=
      le_csSup (hbdd _) (mem_insert_of_mem _ ⟨B, ⟨hB, by omega⟩, rfl⟩)
    have h₂ := hle hB hk.ge
    have h₃ := mul_le_mul_of_nonneg_right hg' (hpos B hB).le
    unfold E
    linarith only [h₁, h₂, h₃, (hpos B hB).le]

private abbrev RootsAt (Bs : Set (LBall d)) (k : ℕ) :=
  {B : LBall d // B ∈ Bs ∧ k ≤ B.label.generation ∧ IsRootBall Bs B}

private def cutUnion (Bs : Set (LBall d)) (k : ℕ) : Set (Vec d) :=
  ballsUnion {B ∈ Bs | k ≤ B.label.generation}

private theorem cutUnion_succ (Bs : Set (LBall d)) (k : ℕ) :
    cutUnion Bs (k + 1) = higherUnion Bs k := by
  rfl

/-- Component enclosure and separation from the cross-generation ratio, the same-generation
spacing, and the local attachment condition. -/
theorem attachedClauseII_of_spacing {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {Bs : Set (LBall d)} {n : ℕ} {M : ℝ} (hd : 0 < d)
    (hpos : ∀ B ∈ Bs, 0 < B.radius) (hM : ∀ B ∈ Bs, B.radius ≤ M)
    (hgen : ∀ B ∈ Bs, B.label.generation ≤ n)
    (hg : 0 ≤ gHole S) (hg' : gHole S ≤ 1 / 1000000)
    (hgap : ∀ B ∈ Bs, ∀ C ∈ Bs, B.label.generation < C.label.generation →
      B.radius ≤ gHole S * C.radius)
    (hsep : ∀ B ∈ Bs, ∀ C ∈ Bs, B ≠ C → B.label.generation = C.label.generation →
      99 * (B.radius + C.radius) ≤ vecEuclideanNorm (B.center - C.center))
    (hI : AttachedClauseI 0 Bs) : AttachedClauseII S Bs := by
  classical
  obtain ⟨E, hEmono, hE₀, hcap, hdrop⟩ := exists_radius_reserve hM hg hg' hpos hgap
  let U := cutUnion Bs
  let C (k : ℕ) (R : RootsAt Bs k) := connectedComponentIn (U k) R.val.center
  let F := 1 + 10 * Real.sqrt (gHole S)
  let P (k : ℕ) : Prop :=
    (⋃ R, C k R) = U k ∧
    (∀ R : RootsAt Bs k, C k R ⊆ eBall R.val.center (F * R.val.radius - E k)) ∧
    ∀ R T : RootsAt Bs k, R ≠ T → ∀ x ∈ C k R, ∀ y ∈ C k T,
      1.2 * min R.val.radius T.val.radius + 2 * E k ≤ vecEuclideanNorm (x - y)
  have hcenter (k : ℕ) (R : RootsAt Bs k) : R.val.center ∈ U k :=
    mem_ballsUnion.mpr ⟨R.val, ⟨R.property.1, R.property.2.1⟩, fixed_eBall_center_mem (hpos _ R.property.1)⟩
  have base : P (n + 1) := by
    have hempty : IsEmpty (RootsAt Bs (n + 1)) :=
      ⟨fun R => by have h := hgen R.val R.property.1; have hh := R.property.2.1; omega⟩
    refine ⟨?_, fun R => (hempty.false R).elim, fun R => (hempty.false R).elim⟩
    ext x
    constructor
    · rintro hx
      obtain ⟨R, _⟩ := mem_iUnion.mp hx
      exact (hempty.false R).elim
    · intro hx
      obtain ⟨B, hB, _⟩ := mem_ballsUnion.mp hx
      have h₁ := hgen B hB.1
      have h₂ := hB.2
      omega
  have step (j : ℕ) (hp : P (j + 1)) : P j := by
    obtain ⟨hcover, henclose, hsepold⟩ := hp
    let Old (R : LBall d) := connectedComponentIn (U (j + 1)) R.center
    let New (D : Set (Vec d)) := {B ∈ Bs | B.label.generation = j ∧ (B.ball ∩ D).Nonempty}
    let Grow (R : LBall d) := Old R ∪ ballsUnion (New (Old R))
    let part (R : RootsAt Bs j) :=
      if j < R.val.label.generation then Grow R.val else R.val.ball
    have hUp : U (j + 1) ⊆ U j := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
      exact mem_ballsUnion.mpr ⟨B, ⟨hB.1, (Nat.le_succ _).trans hB.2⟩, hxB⟩
    have hpart_sub (R : RootsAt Bs j) : part R ⊆ U j := by
      intro x hx
      by_cases hr : j < R.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr] at hx
        rcases hx with h | h
        · exact hUp (connectedComponentIn_subset _ _ h)
        · obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp h
          exact mem_ballsUnion.mpr ⟨B, ⟨hB.1, hB.2.1.ge⟩, hxB⟩
      · rw [show part R = R.val.ball from ite_eq_right hr] at hx
        exact mem_ballsUnion.mpr ⟨R.val, ⟨R.property.1, R.property.2.1⟩, hx⟩
    have hcoverpart : (⋃ R, part R) = U j := by
      apply Subset.antisymm (iUnion_subset hpart_sub)
      intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
      by_cases hb : j < B.label.generation
      · have hxU : x ∈ U (j + 1) := mem_ballsUnion.mpr ⟨B, ⟨hB.1, hb⟩, hxB⟩
        obtain ⟨R, hxR⟩ := mem_iUnion.mp (hcover.symm ▸ hxU)
        let R' : RootsAt Bs j :=
          ⟨R.val, R.property.1, (Nat.le_succ _).trans R.property.2.1, R.property.2.2⟩
        refine mem_iUnion.mpr ⟨R', ?_⟩
        rw [show part R' = Grow R.val from ite_eq_left R.property.2.1]
        exact Or.inl hxR
      · have he : B.label.generation = j := le_antisymm (le_of_not_gt hb) hB.2
        rcases hI B hB.1 with hroot | ⟨parents, u, ha⟩
        · let R : RootsAt Bs j := ⟨B, hB.1, he.ge, hroot⟩
          refine mem_iUnion.mpr ⟨R, ?_⟩
          rw [show part R = B.ball from ite_eq_right hb]
          exact hxB
        · obtain ⟨y, hyB, hyU⟩ := attached_meets_higher hd (hpos B hB.1) ha
          rw [he, ← cutUnion_succ] at hyU
          change y ∈ U (j + 1) at hyU
          obtain ⟨R, hyR⟩ := mem_iUnion.mp (hcover.symm ▸ hyU)
          let R' : RootsAt Bs j :=
            ⟨R.val, R.property.1, (Nat.le_succ _).trans R.property.2.1, R.property.2.2⟩
          refine mem_iUnion.mpr ⟨R', ?_⟩
          rw [show part R' = Grow R.val from ite_eq_left R.property.2.1]
          apply Or.inr
          exact mem_ballsUnion.mpr ⟨B, ⟨hB.1, he, y, hyB, hyR⟩, hxB⟩
    have hopen (R : RootsAt Bs j) : IsOpen (part R) := by
      by_cases hr : j < R.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr]
        exact ((isOpen_ballsUnion _).connectedComponentIn).union (isOpen_ballsUnion _)
      · rw [show part R = R.val.ball from ite_eq_right hr]
        exact isOpen_eBall _ _
    have hctr (R : RootsAt Bs j) : R.val.center ∈ part R := by
      by_cases hr : j < R.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr]
        let R' : RootsAt Bs (j + 1) := ⟨R.val, R.property.1, hr, R.property.2.2⟩
        exact Or.inl (mem_connectedComponentIn (hcenter _ R'))
      · rw [show part R = R.val.ball from ite_eq_right hr]
        exact fixed_eBall_center_mem (hpos _ R.property.1)
    have hconn (R : RootsAt Bs j) : IsPreconnected (part R) := by
      by_cases hr : j < R.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr]
        let R' : RootsAt Bs (j + 1) := ⟨R.val, R.property.1, hr, R.property.2.2⟩
        exact preconnected_augmented_part (fun B hB => hpos B hB.1)
          (mem_connectedComponentIn (hcenter _ R')) isPreconnected_connectedComponentIn
          (fun B hB => hB.2.2)
      · rw [show part R = R.val.ball from ite_eq_right hr]
        exact isPreconnected_eBall (hpos _ R.property.1)
    have hmove {R : LBall d} {x : Vec d} (hx : x ∈ Grow R) :
        ∃ x' ∈ Old R, vecEuclideanNorm (x - x') ≤ E (j + 1) - E j := by
      rcases hx with h | h
      · refine ⟨x, h, ?_⟩
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact sub_nonneg.mpr (hEmono (Nat.le_succ _))
      · obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp h
        obtain ⟨y, hyB, hyR⟩ := hB.2.2
        exact ⟨y, hyR, (norm_sub_lt_sum_of_ball_mem hxB hyB).le.trans (hdrop B hB.1 _ hB.2.1)⟩
    have hroot_sep (R : RootsAt Bs j) (hr : R.val.label.generation = j) {T : LBall d}
        {x y : Vec d} (hx : x ∈ R.val.ball) (hy : y ∈ Grow T) :
        1.4 * R.val.radius ≤ vecEuclideanNorm (x - y) := by
      rcases hy with h | h
      · exact fixed_root_clearance R.property.2.2 hx (by
          rw [hr, ← cutUnion_succ]
          exact connectedComponentIn_subset _ _ h)
      · obtain ⟨B, hB, hyB⟩ := mem_ballsUnion.mp h
        have hne : R.val ≠ B := by
          rintro rfl
          obtain ⟨z, hzB, hzD⟩ := hB.2.2
          have hd := fixed_root_clearance R.property.2.2 hzB (by
            rw [hr, ← cutUnion_succ]
            exact connectedComponentIn_subset _ _ hzD)
          rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hd
          linarith only [hd, hpos _ R.property.1]
        have hs := point_sep_of_centers_sep hx hyB
          (hsep _ R.property.1 _ hB.1 hne (hr.trans hB.2.1.symm))
        linarith only [hs, hpos _ R.property.1, hpos _ hB.1]
    have hsepPart (R T : RootsAt Bs j) (hRT : R ≠ T) (x : Vec d) (hx : x ∈ part R)
        (y : Vec d) (hy : y ∈ part T) :
        1.2 * min R.val.radius T.val.radius + 2 * E j ≤ vecEuclideanNorm (x - y) := by
      by_cases hr : j < R.val.label.generation <;> by_cases ht : j < T.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr] at hx
        rw [show part T = Grow T.val from ite_eq_left ht] at hy
        obtain ⟨a, ha, hxa⟩ := hmove hx
        obtain ⟨b, hb, hyb⟩ := hmove hy
        let R' : RootsAt Bs (j + 1) := ⟨R.val, R.property.1, hr, R.property.2.2⟩
        let T' : RootsAt Bs (j + 1) := ⟨T.val, T.property.1, ht, T.property.2.2⟩
        have hs := hsepold R' T' (fun he => hRT (Subtype.ext (congrArg (fun B : RootsAt Bs (j + 1) => B.val) he))) a ha b hb
        change 1.2 * min R.val.radius T.val.radius + 2 * E (j + 1) ≤ _ at hs
        have h₁ := norm_sub_le_path a x b
        have h₂ := norm_sub_le_path x y b
        rw [vecEuclideanNorm_sub_comm a x] at h₁
        linarith only [hxa, hyb, hs, h₁, h₂]
      · rw [show part R = Grow R.val from ite_eq_left hr] at hx
        rw [show part T = T.val.ball from ite_eq_right ht] at hy
        have hs := hroot_sep T (le_antisymm (le_of_not_gt ht) T.property.2.1) hy hx
        rw [vecEuclideanNorm_sub_comm y x] at hs
        have hsmall := (hcap _ T.property.1 j T.property.2.1).1
        linarith only [hs, hsmall, min_le_right R.val.radius T.val.radius]
      · rw [show part R = R.val.ball from ite_eq_right hr] at hx
        rw [show part T = Grow T.val from ite_eq_left ht] at hy
        have hs := hroot_sep R (le_antisymm (le_of_not_gt hr) R.property.2.1) hx hy
        have hsmall := (hcap _ R.property.1 j R.property.2.1).1
        linarith only [hs, hsmall, min_le_left R.val.radius T.val.radius]
      · rw [show part R = R.val.ball from ite_eq_right hr] at hx
        rw [show part T = T.val.ball from ite_eq_right ht] at hy
        have hRT' : R.val.label.generation = T.val.label.generation :=
          (le_antisymm (le_of_not_gt hr) R.property.2.1).trans
            (le_antisymm (le_of_not_gt ht) T.property.2.1).symm
        have hs := point_sep_of_centers_sep hx hy
          (hsep _ R.property.1 _ T.property.1 (Subtype.val_injective.ne hRT) hRT')
        have hsmall := (hcap _ R.property.1 j R.property.2.1).1
        linarith only [hs, hsmall, min_le_left R.val.radius T.val.radius,
          hpos _ R.property.1, hpos _ T.property.1]
    have hdis : Pairwise (fun R T => Disjoint (part R) (part T)) := by
      intro R T hRT
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h := hsepPart R T hRT x hx x hy
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
      linarith only [h, hE₀ j, lt_min (hpos _ R.property.1) (hpos _ T.property.1)]
    have hparts (R : RootsAt Bs j) : C j R = part R :=
      component_eq_of_partition part hcoverpart hopen hdis (hctr R) (hconn R)
    have hcoveq : (⋃ R, C j R) = U j := by simp only [hparts, hcoverpart]
    refine ⟨hcoveq, ?_, ?_⟩
    · intro R x hx
      rw [hparts] at hx
      by_cases hr : j < R.val.label.generation
      · rw [show part R = Grow R.val from ite_eq_left hr] at hx
        obtain ⟨y, hy, hxy⟩ := hmove hx
        let R' : RootsAt Bs (j + 1) := ⟨R.val, R.property.1, hr, R.property.2.2⟩
        have hy' : vecEuclideanNorm (y - R.val.center) < F * R.val.radius - E (j + 1) :=
          henclose R' hy
        have ht := norm_sub_le_path x y R.val.center
        change vecEuclideanNorm (x - R.val.center) < F * R.val.radius - E j
        linarith only [hy', hxy, ht]
      · rw [show part R = R.val.ball from ite_eq_right hr] at hx
        have hsmall := (hcap _ R.property.1 j R.property.2.1).2
        change vecEuclideanNorm (x - R.val.center) < F * R.val.radius - E j
        unfold F
        linarith only [hsmall, show vecEuclideanNorm (x - R.val.center) < R.val.radius from hx]
    · intro R T hRT x hx y hy
      exact hsepPart R T hRT x (hparts R ▸ hx) y (hparts T ▸ hy)
  have hzero : P 0 := by
    have chain (k : ℕ) (hk : k ≤ n + 1) : P (n + 1 - k) := by
      induction k with
      | zero => simpa only [Nat.sub_zero] using base
      | succ k ih =>
        have he : n + 1 - k = n + 1 - (k + 1) + 1 := by omega
        exact step _ (he ▸ ih (by omega))
    simpa only [Nat.sub_self] using chain (n + 1) le_rfl
  obtain ⟨hcover, henclose, hseparation⟩ := hzero
  have hU0 : U 0 = ballsUnion Bs := by
    unfold U cutUnion
    simp only [Nat.zero_le, and_true, ofPred_mem_eq]
  have hrootIn (R : RootsAt Bs 0) : IsRootIn Bs (C 0 R) R.val := by
    refine ⟨R.property.1, R.property.2.2, ?_⟩
    exact (isPreconnected_eBall (hpos _ R.property.1)).subset_connectedComponentIn
      (fixed_eBall_center_mem (hpos _ R.property.1)) (by
        intro x hx
        exact mem_ballsUnion.mpr ⟨R.val, ⟨R.property.1, Nat.zero_le _⟩, hx⟩)
  have hcomp (D : Set (Vec d)) (hD : D ∈ components (ballsUnion Bs)) :
      ∃ R : RootsAt Bs 0, D = C 0 R := by
    obtain ⟨x, hx, rfl⟩ := hD
    have hxi := hcover.symm ▸ hU0.symm ▸ hx
    obtain ⟨R, hxR⟩ := mem_iUnion.mp hxi
    exact ⟨R, hU0 ▸ (connectedComponentIn_eq hxR).symm⟩
  have huniq (R : RootsAt Bs 0) (T : LBall d) (hT : IsRootIn Bs (C 0 R) T) : T = R.val := by
    let T' : RootsAt Bs 0 := ⟨T, hT.1, Nat.zero_le _, hT.2.1⟩
    by_contra hne
    have hn : R ≠ T' := fun he => hne (congrArg Subtype.val he).symm
    have hx : T.center ∈ T.ball := fixed_eBall_center_mem (hpos T hT.1)
    have h := hseparation R T' hn T.center (hT.2.2 hx) T.center ((hrootIn T').2.2 hx)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
    exact (by
      have hr := hpos _ R.property.1
      have ht' := hpos _ T'.property.1
      linarith only [h, lt_min hr ht', hE₀ 0] : False)
  refine ⟨?_, ?_⟩
  · intro D hD
    obtain ⟨R, rfl⟩ := hcomp D hD
    refine ⟨⟨R.val, hrootIn R, huniq R⟩, ?_⟩
    intro T hT
    rw [huniq R T hT]
    intro x hx
    exact (show vecEuclideanNorm (x - R.val.center) < F * R.val.radius - E 0 from
      henclose R hx).trans_le (sub_le_self _ (hE₀ 0))
  · intro D hD D' hD' hne R T hR hT x hx y hy
    obtain ⟨R₀, rfl⟩ := hcomp D hD
    obtain ⟨T₀, rfl⟩ := hcomp D' hD'
    rw [huniq _ _ hR, huniq _ _ hT]
    have hn : R₀ ≠ T₀ := fun he => hne (he ▸ rfl)
    have h := hseparation R₀ T₀ hn x hx y hy
    linarith only [h, hE₀ 0]

end IsotropicDrift.Construction
