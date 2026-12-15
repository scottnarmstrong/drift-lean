/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.ComponentStep
import IsotropicDrift.Foundations.Gluing.LevelInterface
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Root labels for the annular update

The root index in Section 11 is the label of the nominal ball
retained as a root by the fixed-obstacle construction of Section 7.
-/

public section

open Set Filter MeasureTheory

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem nominalList_isRescaled {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) : IsRescaledList H 1 (nominalList H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hab
    change a = b at hab
    rw [hab]
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ha, le_rfl, by rw [one_mul], ?_⟩
    rw [sub_self, one_mul, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact (hH.1.1 a ha).1.le

/-- The closed obstacle used in the lift of Section 11 meets the
fixed-obstacle specification of Section 8. -/
theorem oldBalls_isFixedObstacleBalls (p : ConstructionParams d) (n : ℕ)
    (st : State d) (hH : IsAdmissibleHierarchy p.S n st.labels) :
    IsFixedObstacleBalls p n (oldBalls p st.labels) :=
  ⟨st.labels, hH, 1, 2.50, nominalList st.labels,
    (by linarith only [one_le_cAttach d]), le_rfl, nominalList_isRescaled hH, by norm_num,
    le_rfl, rfl⟩

private theorem isRootBall_of_mem_oldRoots {p : ConstructionParams d} {st : State d}
    {B : LBall d} (hi : B.toLabel ∈ oldRoots p st) :
    IsRootBall (obstacleBalls 2.50 (nominalList st.labels)) B := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  obtain ⟨B', h⟩ := mem_iUnion.mp hy
  obtain ⟨hB', hy'⟩ := mem_iUnion.mp h
  have hmem : B'.toLabel ∈ oldBalls p st.labels := ⟨B', hB'.1, rfl⟩
  exact Set.disjoint_left.mp (hi.2 B'.toLabel hmem hB'.2) hx hy'

/-- Every root index used in Section 11 comes from a stage label
by multiplying its radius by 2.50, with center and generation preserved. -/
theorem oldRoots_subset_dilated_nominal (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      oldRoots p st ⊆ (fun β : Label d => ⟨β.center, 2.50 * β.radius, β.generation⟩) '' st.labels := by
  apply (fixed_obstacle_attached hd).mono
  intro K α S hfixed n st hH p i hi
  have hkit := hfixed n st.labels hH 1 le_rfl (by linarith only [one_le_cAttach d])
    (nominalList st.labels) (nominalList_isRescaled hH) 2.50 (by norm_num) le_rfl
  obtain ⟨B, ⟨Q, hQ, rfl⟩, rfl⟩ := hi.1
  obtain ⟨c, ⟨β, hβ, rfl⟩, he⟩ :=
    ((hkit.2.2.2 Q hQ).1.mp (isRootBall_of_mem_oldRoots hi))
  exact ⟨β, hβ, by rw [he]; rfl⟩

/-- Finiteness of the annular index at Section 11 follows from
local finiteness of the hierarchy and the center restriction. -/
theorem annIndex_finite (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d) (s : ℝ) (z : Fin d → ℤ),
      (annIndex p st s z).Finite := by
  apply (oldRoots_subset_dilated_nominal hd).mono
  intro K α S hroots n st hH p s z
  let D (β : Label d) : Label d := ⟨β.center, 2.50 * β.radius, β.generation⟩
  let B := eBall (latticePoint z) (4 * s)
  have hB : Bornology.IsBounded B := Metric.isBounded_ball.subset
    (show B ⊆ Metric.ball (latticePoint z) (4 * s) from fun x hx =>
      (norm_le_vecEuclideanNorm (x - latticePoint z)).trans_lt hx)
  refine ((hH.1.2 B hB).image D).subset ?_
  intro i hi
  obtain ⟨β, hβ, rfl⟩ := hroots n st hH p hi.1
  refine ⟨β, ⟨hβ, ?_⟩, rfl⟩
  apply hi.2 (subset_closure ?_)
  exact eBall_center_mem (mul_pos (by norm_num) (mul_pos (by norm_num) (hH.1.1 β hβ).1))

/-- The enlarged annuli of one generation are disjoint, as used in
Section 11. -/
theorem oldRoots_clearAplus_disjoint (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      ∀ i ∈ oldRoots p st, ∀ j ∈ oldRoots p st, i ≠ j → i.generation = j.generation →
      Disjoint (clearAplus i.center i.radius) (clearAplus j.center j.radius) := by
  have hsep : ForHierarchyScales d fun K _ _ => (5 : ℝ) ≤ K.rSep := by
    apply forHierarchyScales_of_threshold 5
    intro _ hK _ _ _
    exact ⟨0, fun _ _ => hK⟩
  apply ((oldRoots_subset_dilated_nominal hd).and hsep).mono
  intro K α S ⟨hroots, hsep⟩ n st hH p i hi j hj hij hgen
  obtain ⟨a, ha, rfl⟩ := hroots n st hH p hi
  obtain ⟨b, hb, rfl⟩ := hroots n st hH p hj
  have hab : a ≠ b := fun h => hij (by rw [h])
  have hsep' := (mul_le_mul_of_nonneg_right hsep
    (add_nonneg (hH.1.1 a ha).1.le (hH.1.1 b hb).1.le)).trans (hH.2.1 a ha b hb hab hgen)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have htri := euclidean_dist_triangle a.center x b.center
  rw [vecEuclideanNorm_sub_comm a.center x] at htri
  have hx' : vecEuclideanNorm (x - a.center) < 1.62 * (2.50 * a.radius) := hx.2
  have hy' : vecEuclideanNorm (x - b.center) < 1.62 * (2.50 * b.radius) := hy.2
  linarith only [hsep', htri, hx', hy', (hH.1.1 a ha).1, (hH.1.1 b hb).1]

private theorem mem_oldRoots_of_isRootBall (p : ConstructionParams d) (st : State d)
    {B : LBall d} (hB : B ∈ obstacleBalls 2.50 (nominalList st.labels))
    (hroot : IsRootBall (obstacleBalls 2.50 (nominalList st.labels)) B) :
    B.toLabel ∈ oldRoots p st := by
  refine ⟨⟨B, hB, rfl⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩ hgen
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hmem : x ∈ higherUnion (obstacleBalls 2.50 (nominalList st.labels))
      B.label.generation :=
    mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨⟨hD, hgen⟩, hy⟩⟩
  have hx' : x ∈ eBall B.center (2.4 * B.radius) ∩
      higherUnion (obstacleBalls 2.50 (nominalList st.labels)) B.label.generation := ⟨hx, hmem⟩
  rw [hroot] at hx'
  exact hx'

/-- The root balls enlarged by 1.15 cover the old obstacle (Section 11). -/
theorem oldObstacle_subset_root_inner_balls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      ∀ x ∈ oldObstacle p st.labels, ∃ i ∈ oldRoots p st,
        0 < i.radius ∧ x ∈ eBall i.center (1.15 * i.radius) := by
  apply ((fixed_obstacle_attached hd).and
    (holeScale_small (by norm_num : (0 : ℝ) < 1 / 1000000))).mono
  intro K α S ⟨hfixed, hg, _⟩ n st hH p x hx
  let L := nominalList st.labels
  let Bs := obstacleBalls 2.50 L
  let W := ballsUnion Bs
  have hxW : x ∈ W := hx
  have hL : IsRescaledList st.labels 1 L := nominalList_isRescaled hH
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have hkit := hfixed n st.labels hH 1 le_rfl hA L hL 2.50 (by norm_num) le_rfl
  let E := connectedComponentIn W x
  have hE : E ∈ components W := ⟨x, hxW, rfl⟩
  obtain ⟨R, hR, _⟩ := (hkit.2.2.1.2.2.1 E hE).1
  have hB : 0 < R.radius := retained_member_pos hd hH hL (by norm_num) le_rfl hR.1
  have hcoef : 1 + 10 * Real.sqrt (gHole S) ≤ 1.15 := by
    have h := Real.sqrt_le_sqrt hg.le
    have h' : Real.sqrt (1 / 1000000 : ℝ) = 1 / 1000 := by
      rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h'] at h
    linarith only [h]
  refine ⟨R.toLabel, mem_oldRoots_of_isRootBall p st hR.1 hR.2.1, hB, ?_⟩
  exact ((hkit.2.2.1.2.2.1 E hE).2 R hR (mem_connectedComponentIn hxW)).trans_le
    (mul_le_mul_of_nonneg_right hcoef hB.le)

/-- The root annulus qualifies for the lift in Section 11 and
Section 8. -/
theorem oldRoots_clearHyp (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (n : ℕ) (st : State d), IsAdmissibleHierarchy S n st.labels →
      ∀ i ∈ oldRoots (⟨K, E, α, S, η, Λ⟩ : ConstructionParams d) st,
        ClearHyp ⟨K, E, α, S, η, Λ⟩ n (oldBalls ⟨K, E, α, S, η, Λ⟩ st.labels)
          i.center i.radius i.generation := by
  have hfixed : ForHierarchyScales d fun K α S =>
      100 * (cRad d * cAttach d) ≤ K.rSep ∧ 100 ≤ K.tau α * S.mBase ∧
      0 < gHole S ∧ 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1 :=
    forHierarchyScales_fixed_geometry fun _ _ _ hsep hm hg hgs => ⟨hsep, hm, hg, hgs⟩
  apply ((oldRoots_subset_dilated_nominal hd).and hfixed).mono
  intro K α S ⟨hroots, hsep, hm, hg, hgs⟩ E η Λ n st hH i hi
  let p : ConstructionParams d := ⟨K, E, α, S, η, Λ⟩
  let L := nominalList st.labels
  let Bs := obstacleBalls 2.50 L
  have hL : IsRescaledList st.labels 1 L := nominalList_isRescaled hH
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  obtain ⟨β, hβ, hβi⟩ := hroots n st hH p hi
  have hii : 0 < i.radius := by rw [← hβi]; exact mul_pos (by norm_num) (hH.1.1 β hβ).1
  have hgen : i.generation = β.generation := (congrArg Label.generation hβi).symm
  refine ⟨hii, hgen.symm ▸ (hH.1.1 β hβ).2.1,
    hgen.symm ▸ Nat.le_succ_of_le (hH.1.1 β hβ).2.2, ?_, ?_⟩
  · rw [← hβi]
    exact ((hH.2.2.1 β hβ).1).trans
      (le_mul_of_one_le_left (hH.1.1 β hβ).1.le (by norm_num))
  · obtain ⟨B, hB, rfl⟩ := hi.1
    rintro _ ⟨T, hT, rfl⟩ hle
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxA⟩
    have hRB : 0 < B.radius := hii
    have hRT : 0 < T.radius := retained_member_pos hd hH hL (by norm_num) le_rfl hT
    have hTclosed : IsClosed (closedEBall T.center T.radius) :=
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    have hxT : vecEuclideanNorm (x - T.center) ≤ T.radius :=
      show x ∈ closedEBall T.center T.radius from
        closure_minimal (fun y hy => le_of_lt (show vecEuclideanNorm (y - T.center) < T.radius from hy))
          hTclosed hx
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hdisj := hi.2 T.toLabel ⟨T, hT, rfl⟩ hlt
      have hxopen : x ∈ eBall B.center (2.4 * B.radius) :=
        (show vecEuclideanNorm (x - B.center) < 1.62 * B.radius from hxA.2).trans
          (by linarith only [hRB])
      have hOpen : IsOpen (eBall B.center (2.4 * B.radius)) :=
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
      have hsub : eBall T.center T.radius ⊆ (eBall B.center (2.4 * B.radius))ᶜ :=
        fun _ hy hyB => Set.disjoint_left.mp hdisj hyB hy
      exact (closure_minimal hsub hOpen.isClosed_compl hx) hxopen
    · have hne : B.label ≠ T.label := by
        intro hEq
        obtain ⟨P, hP, rfl⟩ := hB
        obtain ⟨Q, hQ, rfl⟩ := hT
        have he := retained_label_injOn hd hH hL hA (by norm_num) le_rfl hsep hm hg hgs hP hQ hEq
        subst Q
        have hlo : 1.08 * P.ball.radius < vecEuclideanNorm (x - P.ball.center) := hxA.1
        linarith only [hRB, hxT, hlo]
      have hsep' := retained_centers_separated hd hH hL hA (by norm_num) le_rfl hsep hB hT
        hne heq
      have htri := euclidean_dist_triangle B.center x T.center
      rw [vecEuclideanNorm_sub_comm B.center x] at htri
      have hxA' : vecEuclideanNorm (x - B.center) < 1.62 * B.radius := hxA.2
      linarith only [hsep', htri, hxT, hxA', hRB, hRT]

private theorem reach_root_or_higher_ball {Bs : Set (LBall d)} (hd : 0 < d)
    {k : ℕ} {R g : ℝ} (hg : g ≤ 1 / 2)
    (hpos : ∀ B ∈ Bs, 0 < B.radius) (hI : AttachedClauseI 0 Bs)
    (hcap : ∀ B ∈ Bs, B.label.generation < k → B.radius ≤ R)
    (hgap : ∀ B ∈ Bs, ∀ T ∈ Bs, B.label.generation < T.label.generation →
      B.radius ≤ g * T.radius)
    {E : Set (Vec d)} (hE : E ∈ components (ballsUnion Bs)) :
    ∀ B ∈ Bs, B.label.generation < k → B.ball ⊆ E → ∀ x ∈ B.ball,
      (∃ Q, IsRootIn Bs E Q ∧ Q.label.generation < k) ∨
      ∃ T ∈ Bs, k ≤ T.label.generation ∧ ∃ y ∈ T.ball,
        vecEuclideanNorm (x - y) ≤ 4 * R - 2 * B.radius := by
  have main (m : ℕ) : ∀ B ∈ Bs, B.label.generation < k → k - B.label.generation = m →
      B.ball ⊆ E → ∀ x ∈ B.ball,
        (∃ Q, IsRootIn Bs E Q ∧ Q.label.generation < k) ∨
        ∃ T ∈ Bs, k ≤ T.label.generation ∧ ∃ y ∈ T.ball,
          vecEuclideanNorm (x - y) ≤ 4 * R - 2 * B.radius := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro B hB hBk hm hBE x hxB
      rcases hI B hB with hroot | ⟨P, u, hatt⟩
      · exact Or.inl ⟨B, ⟨hB, hroot, hBE⟩, hBk⟩
      · obtain ⟨z, hzB, hzU⟩ := attached_meets_higher hd (hpos B hB) hatt
        obtain ⟨T, ⟨hT, hBT⟩, hzT⟩ := mem_ballsUnion_iff.mp hzU
        have hstep := (norm_sub_lt_sum_of_ball_mem hxB hzB).le
        by_cases hTk : T.label.generation < k
        · have hTE : T.ball ⊆ E := preconnected_subset_component hE
            (eBall_preconnected _ _) (fun _ hy => mem_ballsUnion_iff.mpr ⟨T, hT, hy⟩)
            hzT (hBE hzB)
          have hsmaller : k - T.label.generation < m := by omega
          rcases ih _ hsmaller T hT hTk rfl hTE z hzT with h | ⟨J, hJ, hJk, y, hyJ, hzy⟩
          · exact Or.inl h
          · have hb := (hgap B hB T hT hBT).trans
              (mul_le_mul_of_nonneg_right hg (hpos T hT).le)
            exact Or.inr ⟨J, hJ, hJk, y, hyJ,
              (euclidean_dist_triangle x z y).trans (by linarith only [hstep, hzy, hb])⟩
        · refine Or.inr ⟨T, hT, le_of_not_gt hTk, z, hzT, hstep.trans ?_⟩
          linarith only [hcap B hB hBk]
  intro B hB hBk hBE x hxB
  exact main _ B hB hBk rfl hBE x hxB

/-- Near the annulus of a fixed root, points in the old obstacle are
either in the root's inner ball or in the collapsed ball of a lower
root (Section 11). -/
theorem oldObstacle_near_root_cases (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      ∀ i ∈ oldRoots p st, ∀ x ∈ oldObstacle p st.labels,
      x ∈ eBall i.center (1.62 * i.radius) →
      x ∈ eBall i.center (1.15 * i.radius) ∨
        ∃ j ∈ oldRoots p st, j.generation < i.generation ∧
          x ∈ eBall j.center (1.62 * j.radius) := by
  have hsc : ForHierarchyScales d fun K α S =>
      100 * (cRad d * cAttach d) ≤ K.rSep ∧ 100 ≤ K.tau α * S.mBase ∧
      0 < gHole S ∧ 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1 :=
    forHierarchyScales_fixed_geometry fun _ _ _ hsep hm hg hs => ⟨hsep, hm, hg, hs⟩
  apply ((fixed_obstacle_attached hd).and hsc).mono
  intro K α S ⟨hfixed, hsep, hm, hg, hgs⟩ n st hH p i hi x hx hxNear
  let L := nominalList st.labels
  let Bs := obstacleBalls 2.50 L
  let W := ballsUnion Bs
  let E := connectedComponentIn W x
  have hxW : x ∈ W := hx
  have hE : E ∈ components W := ⟨x, hxW, rfl⟩
  have hxE : x ∈ E := mem_connectedComponentIn hxW
  have hL : IsRescaledList st.labels 1 L := nominalList_isRescaled hH
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have hkit := hfixed n st.labels hH 1 le_rfl hA L hL 2.50 (by norm_num) le_rfl
  have hpos := fun (B : LBall d) (hB : B ∈ Bs) =>
    retained_member_pos hd hH hL (by norm_num) le_rfl hB
  obtain ⟨I, hI, rfl⟩ := hi.1
  have hip := hpos I hI
  have hgsmall := small_gHole hg hgs
  let k := I.label.generation
  let g := gHole S
  let R := g * I.radius
  have hR : 0 ≤ R := mul_nonneg hg.le hip.le
  have hRsmall : R ≤ I.radius / 100 := by
    have h := mul_le_mul_of_nonneg_right hgsmall hip.le
    change gHole S * I.radius ≤ _
    linarith only [h, hip]
  have hgap := fun (B : LBall d) (hB : B ∈ Bs) (D : LBall d) (hD : D ∈ Bs) hlt =>
    retained_radius_gap hd hH hL hA (by norm_num) le_rfl hm hB hD hlt
  obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hxW
  have hBE : B.ball ⊆ E := preconnected_subset_component hE
    (eBall_preconnected _ _) (fun _ hy => mem_ballsUnion_iff.mpr ⟨B, hB, hy⟩) hxB hxE
  have hreach : (∃ Q, IsRootIn Bs E Q ∧ Q.label.generation < k) ∨
      ∃ T ∈ Bs, k ≤ T.label.generation ∧ ∃ y ∈ T.ball,
        vecEuclideanNorm (x - y) ≤ 4 * R := by
    by_cases hBk : B.label.generation < k
    · rcases reach_root_or_higher_ball (by omega : 0 < d) (hgsmall.trans (by norm_num))
        hpos hkit.2.2.1.2.1 (fun B hB hlt => hgap B hB I hI hlt) hgap hE B hB hBk hBE x hxB with
        h | ⟨T, hT, hTk, y, hyT, hxy⟩
      · exact Or.inl h
      · exact Or.inr ⟨T, hT, hTk, y, hyT, hxy.trans (by linarith only [hpos B hB])⟩
    · refine Or.inr ⟨B, hB, le_of_not_gt hBk, x, hxB, ?_⟩
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
  rcases hreach with ⟨Q, hQ, hQk⟩ | ⟨T, hT, hTk, y, hyT, hxy⟩
  · refine Or.inr ⟨Q.toLabel, mem_oldRoots_of_isRootBall p st hQ.1 hQ.2.1, hQk, ?_⟩
    have h := (hkit.2.2.1.2.2.1 E hE).2 Q hQ hxE
    have hs := Real.sqrt_le_sqrt hgsmall
    rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hs
    exact h.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hs]) (hpos Q hQ.1).le)
  · have hyI : vecEuclideanNorm (y - I.center) < 2.4 * I.radius := by
      have ht := euclidean_dist_triangle y x I.center
      rw [vecEuclideanNorm_sub_comm y x] at ht
      have hxNear' : vecEuclideanNorm (x - I.center) < 1.62 * I.radius := hxNear
      exact ht.trans_lt (by linarith only [hxy, hRsmall, hip, hxNear'])
    rcases lt_or_eq_of_le hTk with hlt | heq
    · exact (Set.disjoint_left.mp (hi.2 T.toLabel ⟨T, hT, rfl⟩ hlt) hyI hyT).elim
    · by_cases hIT : I.label = T.label
      · have he : I = T := by
          obtain ⟨A, hA', rfl⟩ := hI
          obtain ⟨C, hC', rfl⟩ := hT
          exact congrArg Retained.ball
            (retained_label_injOn hd hH hL hA (by norm_num) le_rfl hsep hm hg hgs hA' hC' hIT)
        subst T
        have ht := euclidean_dist_triangle x y I.center
        have hyT' : vecEuclideanNorm (y - I.center) < I.radius := hyT
        apply Or.inl
        change vecEuclideanNorm (x - I.center) < 1.15 * I.radius
        exact ht.trans_lt (by linarith only [hxy, hRsmall, hip, hyT'])
      · have hsep' := retained_centers_separated hd hH hL hA (by norm_num) le_rfl hsep hI hT hIT heq
        have htri := euclidean_dist_triangle I.center y T.center
        rw [vecEuclideanNorm_sub_comm I.center y] at htri
        exfalso
        have hyT' : vecEuclideanNorm (y - T.center) < T.radius := hyT
        linarith only [hsep', htri, hyI, hip, hpos T hT, hyT']

/-- The old obstacle and its closure differ on a null set. This allows
the gradient support statement at Section 11 to be used on the
closed obstacle in the lift in the paper. -/
theorem oldObstacle_closure_ae_subset (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      ∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) → x ∈ oldObstacle p st.labels := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n st hH p
  let L := nominalList st.labels
  let Bs := obstacleBalls 2.50 L
  have hL : IsRescaledList st.labels 1 L := nominalList_isRescaled hH
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have hinj : Set.InjOn LBall.label Bs := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ he
    exact congrArg Retained.ball
      (retained_label_injOn hd hH hL hA (by norm_num) le_rfl hsep hm hg hgs hP hQ he)
  have hfin := locallyFinite_retained_of_injOn hd hH hL hA (by norm_num) le_rfl
    (show Bs ⊆ obstacleBalls 2.50 L from le_rfl) hinj
  have hpos (B : Bs) : 0 < B.val.radius := retained_member_pos hd hH hL
    (by norm_num) le_rfl B.property
  have : Countable Bs := Set.countable_univ_iff.mp (hfin.countable_univ
    (fun B => ⟨B.val.center, eBall_center_mem (hpos B)⟩))
  have hUnion : oldObstacle p st.labels = ⋃ B : Bs, B.val.ball := by
    change ballsUnion Bs = _
    rw [ballsUnion, biUnion_eq_iUnion]
  have hnull (B : Bs) : ∀ᵐ x ∂volume, x ∉ euclideanSphere B.val.center B.val.radius :=
    measure_eq_zero_iff_ae_notMem.mp (Foundations.Gluing.volume_euclideanSphere _ (hpos B))
  filter_upwards [ae_all_iff.mpr hnull] with x hx
  rw [hUnion, hfin.closure_iUnion]
  intro hx'
  obtain ⟨B, hB⟩ := mem_iUnion.mp hx'
  apply mem_iUnion.mpr
  refine ⟨B, ?_⟩
  have hclosed : IsClosed (closedEBall B.val.center B.val.radius) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hle : vecEuclideanNorm (x - B.val.center) ≤ B.val.radius :=
    show x ∈ closedEBall B.val.center B.val.radius from
      closure_minimal (fun y hy => (show vecEuclideanNorm (y - B.val.center) < B.val.radius
        from hy).le) hclosed hB
  refine lt_of_le_of_ne hle ?_
  intro he
  apply hx B
  change vecNormSq (x - B.val.center) = B.val.radius ^ 2
  rw [← vecEuclideanNorm_sq, he]

end IsotropicDrift.Construction

end
