/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Attached
import IsotropicDrift.Proofs.Holes.AttachedPartition
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Roots and separation of attached components
-/

public section

open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open AttachedProofs

variable {d : ℕ} {Bs : Set (LBall d)} {g : ℝ}

private theorem partition_exists {n : ℕ}
    (hn : ∀ B ∈ Bs, B.label.generation ≤ n)
    (hd : 0 < d) (hp : ∀ B ∈ Bs, 0 < B.radius)
    (hb : ∀ k, BddAbove (generationRadii Bs k))
    (hs : ∀ B ∈ Bs, ∀ C ∈ Bs, B ≠ C → B.label.generation = C.label.generation →
      3 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (B.center - C.center))
    {ϑ : ℝ} (hI : AttachedClauseI ϑ Bs) :
    Nonempty (AttachedPartition Bs 0) := by
  have h (q : ℕ) : Nonempty (AttachedPartition Bs (n + 1 - q)) := by
    induction q with
    | zero =>
      have he (B : LBall d) (hm : B ∈ Bs) (hb : n + 1 - 0 ≤ B.label.generation) : False :=
        (Nat.not_succ_le_self n) (hb.trans (hn B hm))
      refine ⟨⟨fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · exact fun R hR => (he R hR.1 hR.2.2).elim
      · exact fun R hR => (he R hR.1 hR.2.2).elim
      · exact fun R hR => (he R hR.1 hR.2.2).elim
      · exact fun R hR => (he R hR.1 hR.2.2).elim
      · exact fun B hB hgen => (he B hB hgen).elim
      · exact fun R hR => (he R hR.1 hR.2.2).elim
      · exact fun R hR => (he R hR.1 hR.2.2).elim
    | succ q ih =>
      by_cases hq : q ≤ n
      · obtain ⟨P⟩ := ih
        have he : n + 1 - q = (n + 1 - (q + 1)) + 1 := by omega
        rw [he] at P
        exact ⟨P.insert hd hp hb hs hI⟩
      · rwa [show n + 1 - (q + 1) = n + 1 - q by omega]
  simpa only [Nat.sub_self] using h (n + 1)

private theorem partition_sep (P : AttachedPartition Bs 0)
    (hbudget : ∀ R ∈ Bs, generationBudget Bs R.label.generation ≤ 1.5 * g * R.radius)
    {R T : LBall d} (hR : R ∈ rootsAt Bs 0) (hT : T ∈ rootsAt Bs 0) (hne : R ≠ T)
    (hgen : T.label.generation ≤ R.label.generation)
    {x y : PDE.Vec d} (hx : x ∈ P.piece R) (hy : y ∈ P.piece T) :
    (1.4 - 6 * g) * T.radius ≤ PDE.vecEuclideanNorm (x - y) := by
  have h := P.separation R hR T hT hne hgen x hx y hy
  have hzero : generationBudget Bs 0 = 0 := by simp only [generationBudget, Finset.range_zero, Finset.sum_empty]
  simp only [hzero, sub_zero] at h
  rw [sub_mul, mul_assoc]
  linarith only [h, hbudget T hT.1]

private theorem pieces_disjoint (P : AttachedPartition Bs 0)
    (hp : ∀ B ∈ Bs, 0 < B.radius) (hg' : g ≤ 1 / 100)
    (hbudget : ∀ R ∈ Bs, generationBudget Bs R.label.generation ≤ 1.5 * g * R.radius)
    {R T : LBall d} (hR : R ∈ rootsAt Bs 0) (hT : T ∈ rootsAt Bs 0) (hne : R ≠ T) :
    Disjoint (P.piece R) (P.piece T) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hgpos : 0 < 1.4 - 6 * g := by linarith only [hg']
  have hc := PDE.vecEuclideanNorm_eq_zero_iff.mpr (sub_self x)
  rcases le_total T.label.generation R.label.generation with h | h
  · have hsep := partition_sep P hbudget hR hT hne h hx hy
    exact (mul_pos hgpos (hp T hT.1)).not_ge (hc ▸ hsep)
  · have hsep := partition_sep P hbudget hT hR hne.symm h hy hx
    exact (mul_pos hgpos (hp R hR.1)).not_ge (hc ▸ hsep)

private theorem piece_eq_component (P : AttachedPartition Bs 0)
    (hdisj : ∀ R ∈ rootsAt Bs 0, ∀ T ∈ rootsAt Bs 0, R ≠ T →
      Disjoint (P.piece R) (P.piece T))
    {D : Set (PDE.Vec d)} (hD : D ∈ components (ballsUnion Bs))
    {R : LBall d} (hR : R ∈ rootsAt Bs 0)
    {x : PDE.Vec d} (hxD : x ∈ D) (hxR : x ∈ P.piece R) : D = P.piece R := by
  classical
  let V := ⋃ T ∈ {T ∈ rootsAt Bs 0 | T ≠ R}, P.piece T
  have hV : IsOpen V := isOpen_iUnion fun T => isOpen_iUnion fun hT => P.isOpen T hT.1
  have hdis : Disjoint (P.piece R) V := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨T, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hT, hy⟩ := mem_iUnion.mp hy
    exact (Set.disjoint_left.mp (hdisj R hR T hT.1 hT.2.symm)) hx hy
  have hcover : D ⊆ P.piece R ∪ V := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_ballsUnion_iff.mp (component_subset hD hy)
    obtain ⟨T, hT, _, hBT⟩ := P.ball_subset B hB (Nat.zero_le _)
    by_cases he : T = R
    · exact Or.inl (he ▸ hBT hyB)
    · exact Or.inr (mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨⟨hT, he⟩, hBT hyB⟩⟩)
  refine ((component_preconnected hD).subset_left_of_subset_union (P.isOpen R hR)
    hV hdis hcover ⟨x, hxD, hxR⟩).antisymm ?_
  exact preconnected_subset_component hD (P.isPreconnected R hR)
    ((P.piece_subset R hR).trans (fun y hy => by
      obtain ⟨B, hB, hyB⟩ := mem_ballsUnion_iff.mp hy
      exact mem_ballsUnion_iff.mpr ⟨B, hB.1, hyB⟩)) hxR hxD

private theorem component_root (P : AttachedPartition Bs 0)
    (hp : ∀ B ∈ Bs, 0 < B.radius)
    (hdisj : ∀ R ∈ rootsAt Bs 0, ∀ T ∈ rootsAt Bs 0, R ≠ T →
      Disjoint (P.piece R) (P.piece T))
    {D : Set (PDE.Vec d)} (hD : D ∈ components (ballsUnion Bs)) :
    ∃! R : LBall d, IsRootIn Bs D R := by
  obtain ⟨x, hxD⟩ := component_nonempty hD
  obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp (component_subset hD hxD)
  obtain ⟨R, hR, _, hBR⟩ := P.ball_subset B hB (Nat.zero_le _)
  have hEq := piece_eq_component P hdisj hD hR hxD (hBR hxB)
  refine ⟨R, ⟨hR.1, hR.2.1, hEq ▸ P.root_subset R hR⟩, ?_⟩
  intro T hT
  by_contra hne
  have hTr : T ∈ rootsAt Bs 0 := ⟨hT.1, hT.2.1, Nat.zero_le _⟩
  have hx : T.center ∈ T.ball := eBall_center_mem (hp T hT.1)
  have hxR : T.center ∈ P.piece R := hEq ▸ hT.2.2 hx
  exact Set.disjoint_left.mp (hdisj T hTr R hR hne) (P.root_subset T hTr hx) hxR

private theorem component_eq_root_piece (P : AttachedPartition Bs 0)
    (hp : ∀ B ∈ Bs, 0 < B.radius)
    (hdisj : ∀ R ∈ rootsAt Bs 0, ∀ T ∈ rootsAt Bs 0, R ≠ T →
      Disjoint (P.piece R) (P.piece T))
    {D : Set (PDE.Vec d)} (hD : D ∈ components (ballsUnion Bs))
    {R : LBall d} (hR : IsRootIn Bs D R) : D = P.piece R := by
  have hr : R ∈ rootsAt Bs 0 := ⟨hR.1, hR.2.1, Nat.zero_le _⟩
  have hx : R.center ∈ R.ball := eBall_center_mem (hp R hR.1)
  exact piece_eq_component P hdisj hD hr (hR.2.2 hx) (P.root_subset R hr hx)

private theorem attached_geometry {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    (hd : 3 ≤ d) {n : ℕ} {H : Set (Label d)}
    (hg' : gHole S ≤ 1 / 100) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H (2 * cRad d * cAttach d) Bs)
    (hgap : ∀ B ∈ Bs, ∀ R ∈ Bs, B.label.generation < R.label.generation →
      B.radius ≤ gHole S * R.radius)
    (hs : ∀ B ∈ Bs, ∀ C ∈ Bs, B ≠ C → B.label.generation = C.label.generation →
      3 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (B.center - C.center))
    {ϑ : ℝ} (hI : AttachedClauseI ϑ Bs) :
    (∀ D ∈ components (ballsUnion Bs), (∃! R : LBall d, IsRootIn Bs D R) ∧
      ∀ R : LBall d, IsRootIn Bs D R →
      (∀ B ∈ Bs, B.ball ⊆ D → B.label.generation ≤ R.label.generation) ∧
      ∀ x ∈ D, ∃ z ∈ R.ball,
        PDE.vecEuclideanNorm (x - z) ≤ 3 * gHole S * R.radius) ∧
    ∀ D ∈ components (ballsUnion Bs), ∀ D' ∈ components (ballsUnion Bs), D ≠ D' →
      ∀ R R' : LBall d, IsRootIn Bs D R → IsRootIn Bs D' R' →
      R'.label.generation ≤ R.label.generation → ∀ x ∈ D, ∀ y ∈ D',
        (1.4 - 6 * gHole S) * R'.radius ≤ PDE.vecEuclideanNorm (x - y) := by
  have hg : 0 ≤ gHole S := by unfold gHole gammaStar cRad cAttach mAttach ScaleParameters.r; positivity
  have hc : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have ha : 0 ≤ 2 * cRad d * cAttach d := by unfold cRad cAttach mAttach; positivity
  have hp (B : LBall d) (hB : B ∈ Bs) := ((hH.1.1 _ (hL.2 B hB).1).1).trans_le (hL.2 B hB).2.1
  have hb (k : ℕ) : BddAbove (generationRadii Bs k) := by
    refine ⟨(2 * cRad d * cAttach d) *
      (S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k), ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    have hw := (hH.2.2.1 B.label (hL.2 B hB.1).1).2
    rw [hB.2] at hw
    exact (hL.2 B hB.1).2.2.1.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (hH.1.1 _ (hL.2 B hB.1).1).1.le hc).trans hw) ha)
  obtain ⟨P⟩ := partition_exists (fun B hB => (hH.1.1 _ (hL.2 B hB).1).2.2)
    (by omega) hp hb hs hI
  have hbud (R : LBall d) (hR : R ∈ Bs) :=
    generationBudget_le hg (by linarith only [hg']) hp hb hgap _ R hR le_rfl
  have hdisj := fun R hR T hT hne => pieces_disjoint P hp hg' hbud
    (R := R) (T := T) hR hT hne
  constructor
  · intro D hD
    refine ⟨component_root P hp hdisj hD, ?_⟩
    intro R hR
    have hEq := component_eq_root_piece P hp hdisj hD hR
    have hr : R ∈ rootsAt Bs 0 := ⟨hR.1, hR.2.1, Nat.zero_le _⟩
    constructor
    · intro B hB hBD
      obtain ⟨T, hT, hgen, hBT⟩ := P.ball_subset B hB (Nat.zero_le _)
      have hEq' : T = R := by
        by_contra hne
        have hcen : B.center ∈ B.ball := eBall_center_mem (hp B hB)
        exact Set.disjoint_left.mp (hdisj T hT R hr hne) (hBT hcen) (hEq ▸ hBD hcen)
      exact hEq' ▸ hgen
    · intro x hx
      obtain ⟨z, hz, hdist⟩ := P.near_root R hr x (hEq ▸ hx)
      have hzero : generationBudget Bs 0 = 0 := by
        simp only [generationBudget, Finset.range_zero, Finset.sum_empty]
      simp only [hzero, sub_zero] at hdist
      exact ⟨z, hz, by linarith only [hdist, hbud R hR.1]⟩
  · intro D hD D' hD' hne R R' hR hR' hgen x hx y hy
    have hEq := component_eq_root_piece P hp hdisj hD hR
    have hEq' := component_eq_root_piece P hp hdisj hD' hR'
    have hne' : R ≠ R' := fun he => hne (hEq.trans (he ▸ hEq'.symm))
    exact partition_sep P hbud ⟨hR.1, hR.2.1, Nat.zero_le _⟩
      ⟨hR'.1, hR'.2.1, Nat.zero_le _⟩ hne' hgen (hEq ▸ hx) (hEq' ▸ hy)

private theorem attached_scales (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => gHole S ≤ 1 / 100 ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ Bs : Set (LBall d), IsRescaledList H (2 * cRad d * cAttach d) Bs →
        (∀ B ∈ Bs, ∀ R ∈ Bs, B.label.generation < R.label.generation →
          B.radius ≤ gHole S * R.radius) ∧
        (∀ B ∈ Bs, ∀ C ∈ Bs, B ≠ C → B.label.generation = C.label.generation →
          3 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (B.center - C.center)) := by
  let A := 2 * cRad d * cAttach d
  have hc : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have ha : 1 ≤ cAttach d := hc.trans (((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
    (cRad_lt_mAttach_pow_lt_cAttach hd).2).le)
  have hA : 1 ≤ A := by
    unfold A
    exact (show (1 : ℝ) ≤ 2 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num) hc).trans
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (zero_le_one.trans hc)) ha))
  apply forHierarchyScales_of_threshold (4 * A)
  intro K hK α hα _
  have hsep : A ≤ K.rSep := (le_mul_of_one_le_left (zero_le_one.trans hA)
    (by norm_num : (1 : ℝ) ≤ 4)).trans hK
  obtain ⟨N₁, hN₁⟩ := hierarchy_separation_threshold (K := K) (α := α) hd hsep
  obtain ⟨N₂, hN₂⟩ := holeScale_small_threshold K α hα (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨max N₁ N₂, fun S hS => ⟨(hN₂ S ((le_max_right _ _).trans hS)).1.le, ?_⟩⟩
  intro n H hH Bs hL
  obtain ⟨hgap, hs⟩ := hN₁ S ((le_max_left _ _).trans hS) n H hH A hA le_rfl Bs hL
  refine ⟨hgap, ?_⟩
  intro B hB C hC hne heq
  have hn : B.label ≠ C.label := fun he => hne (hL.1 hB hC he)
  have hcoef := (le_div_iff₀ (zero_lt_one.trans_le hA)).mpr hK
  have hp (B : LBall d) (hB : B ∈ Bs) := ((hH.1.1 _ (hL.2 B hB).1).1).trans_le (hL.2 B hB).2.1
  exact (mul_le_mul_of_nonneg_right (show 3 ≤ K.rSep / A - 1 by linarith only [hcoef])
    (add_nonneg (hp B hB).le (hp C hC).le)).trans (hs B hB C hC hn heq)

/-- **`d.attached`, the list property and (i) imply (ii)** (Section 7). -/
theorem attached_clauseII_of_clauseI (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ varthetaD d →
      ∀ Bs : Set (LBall d), IsRescaledList H (2 * cRad d * cAttach d) Bs →
      AttachedClauseI ϑ Bs → AttachedClauseII S Bs := by
  apply (attached_scales hd).mono
  intro K α S ⟨hg, hsep⟩ n H hH ϑ _ _ Bs hL hI
  obtain ⟨hgap, hs⟩ := hsep n H hH Bs hL
  obtain ⟨hr, hsep⟩ := attached_geometry hd hg hH hL hgap hs hI
  have hp (B : LBall d) (hB : B ∈ Bs) :=
    ((hH.1.1 _ (hL.2 B hB).1).1).trans_le (hL.2 B hB).2.1
  have hg₀ : 0 ≤ gHole S := by unfold gHole gammaStar cRad cAttach mAttach ScaleParameters.r; positivity
  have hsqrt : 3 * gHole S ≤ 10 * Real.sqrt (gHole S) := by
    have hs := Real.sqrt_le_sqrt (hg.trans (by norm_num : (1 / 100 : ℝ) ≤ 1))
    rw [Real.sqrt_one] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (gHole S))
    rw [mul_one, ← pow_two, Real.sq_sqrt hg₀] at hmul
    linarith only [hmul, Real.sqrt_nonneg (gHole S)]
  constructor
  · intro D hD
    refine ⟨(hr D hD).1, ?_⟩
    intro R hR x hx
    obtain ⟨z, hz, hdist⟩ := (hr D hD).2 R hR |>.2 x hx
    change PDE.vecEuclideanNorm (x - R.center) < _
    change PDE.vecEuclideanNorm (z - R.center) < R.radius at hz
    have hm := mul_le_mul_of_nonneg_right hsqrt (hp R hR.1).le
    rw [add_mul, one_mul]
    linarith only [euclidean_dist_triangle x z R.center, hz, hdist, hm]
  · intro D hD D' hD' hne R R' hR hR' x hx y hy
    have hc : (1.2 : ℝ) ≤ 1.4 - 6 * gHole S := by linarith only [hg]
    rcases le_total R'.label.generation R.label.generation with h | h
    · exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hc (hp R' hR'.1).le)).trans
        (hsep D hD D' hD' hne R R' hR hR' h x hx y hy)
    · rw [PDE.vecEuclideanNorm_sub_comm]
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hc (hp R hR.1).le)).trans
        (hsep D' hD' D hD hne.symm R' R hR' hR h y hy x hx)

/-- The stronger facts of the same proof (Section 7): the root has the largest generation in its
component, the component lies within `3 g r_D` of the root ball, and components with
`k_{D'} ≤ k_D` are at distance at least `(1.4 - 6g) r_{D'}`. -/
theorem attached_root_structure (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ varthetaD d →
      ∀ Bs : Set (LBall d), IsRescaledList H (2 * cRad d * cAttach d) Bs →
      AttachedClauseI ϑ Bs →
      (∀ D ∈ components (ballsUnion Bs), ∀ R : LBall d, IsRootIn Bs D R →
        (∀ B ∈ Bs, B.ball ⊆ D → B.label.generation ≤ R.label.generation) ∧
        ∀ x ∈ D, eucInfDist x R.ball ≤ ENNReal.ofReal (3 * gHole S * R.radius)) ∧
      ∀ D ∈ components (ballsUnion Bs), ∀ D' ∈ components (ballsUnion Bs), D ≠ D' →
        ∀ R R' : LBall d, IsRootIn Bs D R → IsRootIn Bs D' R' →
        R'.label.generation ≤ R.label.generation → ∀ x ∈ D, ∀ y ∈ D',
          (1.4 - 6 * gHole S) * R'.radius ≤ PDE.vecEuclideanNorm (x - y) := by
  apply (attached_scales hd).mono
  intro K α S ⟨hg, hsep⟩ n H hH ϑ _ _ Bs hL hI
  obtain ⟨hgap, hs⟩ := hsep n H hH Bs hL
  obtain ⟨hr, hsep⟩ := attached_geometry hd hg hH hL hgap hs hI
  refine ⟨?_, hsep⟩
  intro D hD R hR
  obtain ⟨hgen, hnear⟩ := (hr D hD).2 R hR
  refine ⟨hgen, ?_⟩
  intro x hx
  obtain ⟨z, hz, hdist⟩ := hnear x hx
  exact ((iInf_le _ z).trans (iInf_le _ hz)).trans (ENNReal.ofReal_le_ofReal hdist)

end IsotropicDrift.Construction

end
