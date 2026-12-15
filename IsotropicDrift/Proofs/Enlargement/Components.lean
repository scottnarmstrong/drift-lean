/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Attached
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Foundations.GeomGram.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-!
# Components of an attached family

At each descending generation, older components are enlarged by the new
balls that meet them. The supremum of the unplaced radii drops by at least
`(1 - g)b` when a ball of radius `b` is placed, and pays for the change
in containment and separation.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_triangle (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (a - b) (b - c)

private theorem center_mem_ball (B : LBall d) (hB : 0 < B.radius) : B.center ∈ B.ball := by
  change vecEuclideanNorm (B.center - B.center) < B.radius
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact hB

private theorem preconnected_ball (B : LBall d) : IsPreconnected B.ball := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  change vecEuclideanNorm (a • x + b • y - B.center) < B.radius
  change vecEuclideanNorm (x - B.center) < B.radius at hx
  change vecEuclideanNorm (y - B.center) < B.radius at hy
  have he : a • x + b • y - B.center = a • (x - B.center) + b • (y - B.center) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [he]
  have h := vecEuclideanNorm_add_le (a • (x - B.center)) (b • (y - B.center))
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  rcases ha.eq_or_lt with hzero | ha'
  · have hb' : 0 < b := by linarith only [hzero, hab]
    linarith only [h, mul_le_mul_of_nonneg_left hx.le ha, mul_lt_mul_of_pos_left hy hb',
      congrArg (fun t => t * B.radius) hab]
  · linarith only [h, mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb,
      congrArg (fun t => t * B.radius) hab]

private theorem ball_diameter_le {B : LBall d} {x y : Vec d} (hx : x ∈ B.ball) (hy : y ∈ B.ball) :
    vecEuclideanNorm (x - y) ≤ 2 * B.radius := by
  have ht := norm_sub_triangle x B.center y
  rw [vecEuclideanNorm_sub_comm B.center y] at ht
  change vecEuclideanNorm (x - B.center) < B.radius at hx
  change vecEuclideanNorm (y - B.center) < B.radius at hy
  linarith only [ht, hx, hy]

private theorem root_far_from_higher {W : Set (LBall d)} {B : LBall d} {x y : Vec d}
    (hroot : IsRootBall W B) (hx : x ∈ B.ball) (hy : y ∈ higherUnion W B.label.generation) :
    1.4 * B.radius ≤ vecEuclideanNorm (x - y) := by
  have hy' : 2.4 * B.radius ≤ vecEuclideanNorm (y - B.center) := le_of_not_gt fun h => by
    have hm : y ∈ eBall B.center (2.4 * B.radius) ∩ higherUnion W B.label.generation := ⟨h, hy⟩
    rw [hroot] at hm
    exact notMem_empty _ hm
  have ht := norm_sub_triangle y x B.center
  rw [vecEuclideanNorm_sub_comm y x] at ht
  change vecEuclideanNorm (x - B.center) < B.radius at hx
  linarith only [hy', ht, hx]

private theorem ball_far_of_sameGen {A B : LBall d} {x y : Vec d} (ha : x ∈ A.ball) (hb : y ∈ B.ball)
    (hAp : 0 < A.radius) (hBp : 0 < B.radius)
    (hsep : 100000000 * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) :
    1.4 * A.radius ≤ vecEuclideanNorm (x - y) := by
  have ht := norm_sub_triangle A.center x B.center
  rw [vecEuclideanNorm_sub_comm A.center x] at ht
  have ht' := norm_sub_triangle x y B.center
  change vecEuclideanNorm (x - A.center) < A.radius at ha
  change vecEuclideanNorm (y - B.center) < B.radius at hb
  linarith only [ht, ht', ha, hb, hAp, hBp, hsep]

private theorem attached_inter_higher {ϑ : ℝ} {W P : Set (LBall d)} {B : LBall d} {u : Vec d}
    (hd : 3 ≤ d) (hb : 0 < B.radius) (h : IsAttachedVia ϑ W B P u) :
    (B.ball ∩ higherUnion W B.label.generation).Nonempty := by
  obtain ⟨C, hc⟩ := h.1
  let y := B.center - (1 / 2 * B.radius) • u
  have hu := h.2.2.1
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hy : y ∈ eBall y (B.radius / (7 * Real.sqrt d)) := by
    change vecEuclideanNorm (y - y) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity
  have hb' : y ∈ B.ball := by
    change vecEuclideanNorm (B.center - (1 / 2 * B.radius) • u - B.center) < _
    rw [sub_sub_cancel_left, vecEuclideanNorm_neg, vecEuclideanNorm_smul, hu, mul_one,
      abs_of_pos (by positivity)]
    linarith only [hb]
  exact ⟨y, hb', mem_iUnion₂_of_mem (h.2.1 C hc) ((h.2.2.2.2 C hc).2.2 hy)⟩

private def upperFamily (W : Set (LBall d)) (j : ℕ) : Set (LBall d) :=
  {B ∈ W | j ≤ B.label.generation}

private def rootAt (W : Set (LBall d)) (j : ℕ) (R : LBall d) : Prop :=
  R ∈ W ∧ IsRootBall W R ∧ j ≤ R.label.generation

private structure ComponentFamily (W : Set (LBall d)) (b : ℕ → ℝ)
    (j : ℕ) (F : LBall d → Set (Vec d)) : Prop where
  cover : (⋃ R, ⋃ (_ : rootAt W j R), F R) = ballsUnion (upperFamily W j)
  root_subset : ∀ R, rootAt W j R → R.ball ⊆ F R
  isOpen : ∀ R, rootAt W j R → IsOpen (F R)
  connected : ∀ R, rootAt W j R → IsPreconnected (F R)
  bound : ∀ R, rootAt W j R → F R ⊆ eBall R.center (R.radius + 3 * (b R.label.generation - b j))
  far : ∀ R R', rootAt W j R → rootAt W j R' → R ≠ R' →
    ∀ x ∈ F R, ∀ y ∈ F R',
      1.4 * min R.radius R'.radius - 6 * (b (min R.label.generation R'.label.generation) - b j) ≤
        vecEuclideanNorm (x - y)

private theorem ComponentFamily.subset {W : Set (LBall d)} {b : ℕ → ℝ}
    {j : ℕ} {F : LBall d → Set (Vec d)} (h : ComponentFamily W b j F)
    {R : LBall d} (hR : rootAt W j R) : F R ⊆ ballsUnion (upperFamily W j) := by
  rw [← h.cover]
  exact subset_biUnion_of_mem (u := F) hR

private theorem ComponentFamily.sep {W : Set (LBall d)} {b : ℕ → ℝ}
    {j : ℕ} {F : LBall d → Set (Vec d)} {g : ℝ} (h : ComponentFamily W b j F)
    (hpos : ∀ A ∈ W, 0 < A.radius)
    (h₀ : ∀ j, 0 ≤ b j) (hg : g ≤ 1 / 100)
    (hbudget : ∀ R ∈ W, b R.label.generation ≤ g * R.radius)
    (hgap : ∀ A ∈ W, ∀ B ∈ W, A.label.generation < B.label.generation → A.radius ≤ g * B.radius)
    {R R' : LBall d} (hR : rootAt W j R) (hR' : rootAt W j R') (hne : R ≠ R')
    {x y : Vec d} (hx : x ∈ F R) (hy : y ∈ F R') :
    1.2 * min R.radius R'.radius ≤ vecEuclideanNorm (x - y) := by
  have hf := h.far R R' hR hR' hne x hx y hy
  have hOrder (A B : LBall d) (hA : A ∈ W) (hB : B ∈ W)
      (hlt : A.label.generation < B.label.generation) : A.radius ≤ B.radius :=
    (hgap A hA B hB hlt).trans (mul_le_of_le_one_left (hpos _ hB).le (by linarith only [hg]))
  have hA : b (min R.label.generation R'.label.generation) ≤ g * min R.radius R'.radius := by
    rcases lt_trichotomy R.label.generation R'.label.generation with hlt | he | hgt
    · rw [min_eq_left hlt.le, min_eq_left (hOrder R R' hR.1 hR'.1 hlt)]
      exact hbudget R hR.1
    · rw [min_eq_left he.le]
      have ha := hbudget R hR.1
      have hb := hbudget R' hR'.1
      rw [← he] at hb
      rcases le_total R.radius R'.radius with hr | hr
      · simpa only [min_eq_left hr] using ha
      · simpa only [min_eq_right hr] using hb
    · rw [min_eq_right hgt.le, min_eq_right (hOrder R' R hR'.1 hR.1 hgt)]
      exact hbudget R' hR'.1
  have hr : 0 ≤ min R.radius R'.radius := le_min (hpos _ hR.1).le (hpos _ hR'.1).le
  have hh := mul_le_mul_of_nonneg_right hg hr
  linarith only [hf, hA, hh, hr, h₀ j]

private theorem componentFamily_descend {W : Set (LBall d)} {b : ℕ → ℝ} {ϑ : ℝ}
    {j : ℕ} {F : LBall d → Set (Vec d)}
    (hd : 3 ≤ d) (h : ComponentFamily W b (j + 1) F)
    (hpos : ∀ A ∈ W, 0 < A.radius)
    (hI : AttachedClauseI ϑ W)
    (hsep : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → A.label.generation = B.label.generation →
      100000000 * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center))
    (hdrop : 0 ≤ b (j + 1) - b j)
    (hpay : ∀ A ∈ W, A.label.generation = j → 2 * A.radius ≤ 3 * (b (j + 1) - b j)) :
    ∃ F', ComponentFamily W b j F' := by
  classical
  let addTo (R : LBall d) := {A ∈ W | A.label.generation = j ∧ (A.ball ∩ F R).Nonempty}
  let F' (R : LBall d) := if R.label.generation = j then R.ball else F R ∪ ballsUnion (addTo R)
  have hOld (R : LBall d) (hR : rootAt W j R) (hne : R.label.generation ≠ j) :
      rootAt W (j + 1) R := ⟨hR.1, hR.2.1, by have := hR.2.2; omega⟩
  have hOldMem (R : LBall d) (hR : rootAt W (j + 1) R) : F R ⊆ F' R := by
    have hn : R.label.generation ≠ j := by have := hR.2.2; omega
    rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn]
    exact subset_union_left
  have hIn (R : LBall d) (hR : rootAt W j R) : F' R ⊆ ballsUnion (upperFamily W j) := by
    by_cases hn : R.label.generation = j
    · rw [show F' R = R.ball from ite_eq_left hn]
      exact subset_biUnion_of_mem (u := LBall.ball) ⟨hR.1, hR.2.2⟩
    · rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn]
      apply union_subset
      · exact (h.subset (hOld R hR hn)).trans
          (iUnion₂_mono' fun A hA => ⟨A, ⟨hA.1, Nat.le_of_succ_le hA.2⟩, subset_rfl⟩)
      · exact iUnion₂_mono' fun A hA => ⟨A, ⟨hA.1, hA.2.1.ge⟩, subset_rfl⟩
  have hAnchor (R : LBall d) (hR : rootAt W j R) : R.ball ⊆ F' R := by
    by_cases hn : R.label.generation = j
    · rw [show F' R = R.ball from ite_eq_left hn]
    · exact (h.root_subset R (hOld R hR hn)).trans (hOldMem R (hOld R hR hn))
  have hWitness (R : LBall d) (hR : rootAt W j R) (hn : R.label.generation ≠ j)
      (x : Vec d) (hx : x ∈ F' R) :
      ∃ y ∈ F R, vecEuclideanNorm (x - y) ≤ 3 * (b (j + 1) - b j) := by
    rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn] at hx
    rcases hx with hx | hx
    · refine ⟨x, hx, ?_⟩
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [hdrop]
    · obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, hyA, hyR⟩ := hA.2.2
      exact ⟨y, hyR, (ball_diameter_le hxA hyA).trans (hpay A hA.1 hA.2.1)⟩
  have hNearNew (R R' : LBall d) (hR : rootAt W j R) (hR' : rootAt W j R')
      (hne : R ≠ R') (hn : R.label.generation = j) (x y : Vec d) (hx : x ∈ F' R) (hy : y ∈ F' R') :
      1.4 * min R.radius R'.radius ≤ vecEuclideanNorm (x - y) := by
    rw [show F' R = R.ball from ite_eq_left hn] at hx
    have hfar : 1.4 * R.radius ≤ vecEuclideanNorm (x - y) := by
      by_cases hn' : R'.label.generation = j
      · rw [show F' R' = R'.ball from ite_eq_left hn'] at hy
        exact ball_far_of_sameGen hx hy (hpos _ hR.1) (hpos _ hR'.1)
          (hsep _ hR.1 _ hR'.1 hne (hn.trans hn'.symm))
      rw [show F' R' = F R' ∪ ballsUnion (addTo R') from ite_eq_right hn'] at hy
      rcases hy with hy | hy
      · apply root_far_from_higher hR.2.1 hx
        rw [hn]
        exact (h.subset (hOld R' hR' hn')) hy
      · obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp hy
        have hRA : R ≠ A := by
          intro he
          subst A
          obtain ⟨w, hwR, hw'⟩ := hA.2.2
          have hwU := h.subset (hOld R' hR' hn') hw'
          have hwU' : w ∈ higherUnion W R.label.generation := by rw [hn]; exact hwU
          have hc := root_far_from_higher hR.2.1 hwR hwU'
          rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hc
          linarith only [hc, hpos R hR.1]
        exact ball_far_of_sameGen hx hyA (hpos _ hR.1) (hpos _ hA.1)
          (hsep _ hR.1 _ hA.1 hRA (hn.trans hA.2.1.symm))
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hfar
  refine ⟨F', ?_, hAnchor, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · exact iUnion₂_subset hIn
    · intro x hx
      obtain ⟨A, ⟨hA, hg⟩, hxA⟩ := mem_iUnion₂.mp hx
      rcases hg.eq_or_lt with he | he
      · have heg := he.symm
        rcases hI A hA with root | ⟨P, u, hatt⟩
        · have hR : rootAt W j A := ⟨hA, root, hg⟩
          exact mem_iUnion₂_of_mem hR (hAnchor A hR hxA)
        · obtain ⟨y, hyA, hyU⟩ := attached_inter_higher hd (hpos A hA) hatt
          rw [heg] at hyU
          change y ∈ ballsUnion (upperFamily W (j + 1)) at hyU
          rw [← h.cover] at hyU
          obtain ⟨R, hr, hyR⟩ := mem_iUnion₂.mp hyU
          have hR : rootAt W j R := ⟨hr.1, hr.2.1, Nat.le_of_succ_le hr.2.2⟩
          have hn : R.label.generation ≠ j := by have := hr.2.2; omega
          have hxF : x ∈ F' R := by
            rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn]
            exact Or.inr (mem_iUnion₂_of_mem (show A ∈ addTo R from ⟨hA, heg, y, hyA, hyR⟩) hxA)
          exact mem_iUnion₂_of_mem hR hxF
      · have hxW : x ∈ ballsUnion (upperFamily W (j + 1)) := mem_iUnion₂_of_mem ⟨hA, he⟩ hxA
        rw [← h.cover] at hxW
        obtain ⟨R, hr, hxR⟩ := mem_iUnion₂.mp hxW
        exact mem_iUnion₂_of_mem (show rootAt W j R from ⟨hr.1, hr.2.1, Nat.le_of_succ_le hr.2.2⟩)
          (hOldMem R hr hxR)
  · intro R hR
    by_cases hn : R.label.generation = j
    · rw [show F' R = R.ball from ite_eq_left hn]
      exact enlargement_isOpen_eBall _ _
    · rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn]
      exact (h.isOpen R (hOld R hR hn)).union
        (isOpen_iUnion fun A => isOpen_iUnion fun _ => enlargement_isOpen_eBall A.center A.radius)
  · intro R hR
    by_cases hn : R.label.generation = j
    · rw [show F' R = R.ball from ite_eq_left hn]
      exact preconnected_ball _
    · rw [show F' R = F R ∪ ballsUnion (addTo R) from ite_eq_right hn]
      have hr := hOld R hR hn
      have hc := h.root_subset R hr (center_mem_ball R (hpos _ hR.1))
      apply isPreconnected_of_forall R.center
      rintro x (hx | hx)
      · exact ⟨F R, subset_union_left, hc, hx, h.connected R hr⟩
      · obtain ⟨A, ha, hxa⟩ := mem_iUnion₂.mp hx
        exact ⟨F R ∪ A.ball, union_subset_union (Subset.rfl)
          (subset_biUnion_of_mem (u := LBall.ball) ha), Or.inl hc, Or.inr hxa,
          (h.connected R hr).union' (inter_comm _ _ ▸ ha.2.2) (preconnected_ball _)⟩
  · intro R hR x hx
    by_cases hn : R.label.generation = j
    · rw [show F' R = R.ball from ite_eq_left hn] at hx
      change x ∈ eBall R.center R.radius at hx
      simpa only [hn, sub_self, mul_zero, add_zero] using hx
    · obtain ⟨y, hy, hxy⟩ := hWitness R hR hn x hx
      have ht := norm_sub_triangle x y R.center
      have hy' := h.bound R (hOld R hR hn) hy
      change vecEuclideanNorm (y - R.center) < _ at hy'
      change vecEuclideanNorm (x - R.center) < _
      linarith only [ht, hy', hxy]
  · intro R R' hR hR' hne x hx y hy
    by_cases hn : R.label.generation = j
    · rw [hn, min_eq_left hR'.2.2, sub_self, mul_zero, sub_zero]
      exact hNearNew R R' hR hR' hne hn x y hx hy
    by_cases hn' : R'.label.generation = j
    · rw [hn', min_eq_right hR.2.2, sub_self, mul_zero, sub_zero,
        min_comm R.radius R'.radius, vecEuclideanNorm_sub_comm]
      exact hNearNew R' R hR' hR hne.symm hn' y x hy hx
    obtain ⟨u, hu, hxu⟩ := hWitness R hR hn x hx
    obtain ⟨v, hv, hyv⟩ := hWitness R' hR' hn' y hy
    have hFar := h.far R R' (hOld R hR hn) (hOld R' hR' hn') hne u hu v hv
    have htri := norm_sub_triangle u x v
    have htri' := norm_sub_triangle x y v
    rw [vecEuclideanNorm_sub_comm u x] at htri
    linarith only [hFar, htri, htri', hxu, hyv]

private theorem componentFamily_at_zero {W : Set (LBall d)} {b : ℕ → ℝ} {ϑ : ℝ} {N : ℕ}
    (hd : 3 ≤ d) (hgen : ∀ A ∈ W, A.label.generation ≤ N)
    (hpos : ∀ A ∈ W, 0 < A.radius) (hI : AttachedClauseI ϑ W)
    (hsep : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → A.label.generation = B.label.generation →
      100000000 * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center))
    (hb : Monotone b)
    (hpay : ∀ j, ∀ A ∈ W, A.label.generation = j → 2 * A.radius ≤ 3 * (b (j + 1) - b j)) :
    ∃ F, ComponentFamily W b 0 F := by
  have hAux (m : ℕ) : ∀ j, j + m = N + 1 → ∃ F, ComponentFamily W b j F := by
    induction m with
    | zero =>
      intro j hj
      have hNone (A : LBall d) : A ∉ upperFamily W j := fun h => by
        have ha := hgen A h.1
        have hg := h.2
        omega
      refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨R, _, hxR⟩ := mem_iUnion₂.mp hx
          exact (notMem_empty _ hxR).elim
        · intro hx
          obtain ⟨A, ha, _⟩ := mem_iUnion₂.mp hx
          exact (hNone A ha).elim
      · intro R hR
        exact (hNone R ⟨hR.1, hR.2.2⟩).elim
      · exact fun _ _ => isOpen_empty
      · exact fun _ _ => isPreconnected_empty
      · exact fun _ _ => empty_subset _
      · intro R R' hR
        exact (hNone R ⟨hR.1, hR.2.2⟩).elim
    | succ m ih =>
      intro j hj
      obtain ⟨F, hF⟩ := ih (j + 1) (by omega)
      exact componentFamily_descend hd hF hpos hI hsep
        (sub_nonneg.mpr (hb (Nat.le_succ j))) (hpay j)
  exact hAux (N + 1) 0 (by omega)

/-- The list bounds and clause (i) imply clause (ii) of the attached union
definition (Section 7). -/
theorem attachedClauseII_of_clauseI {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {W : Set (LBall d)} {ϑ : ℝ} {N : ℕ} {Rcap : ℝ}
    (hd : 3 ≤ d) (hgen : ∀ A ∈ W, A.label.generation ≤ N)
    (hrcap : 0 ≤ Rcap) (hcap : ∀ A ∈ W, A.radius ≤ Rcap)
    (hpos : ∀ A ∈ W, 0 < A.radius)
    (hg0 : 0 ≤ gHole S) (hg : gHole S ≤ 1 / 100)
    (hgap : ∀ A ∈ W, ∀ B ∈ W, A.label.generation < B.label.generation → A.radius ≤ gHole S * B.radius)
    (hsep : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → A.label.generation = B.label.generation →
      100000000 * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center))
    (hI : AttachedClauseI ϑ W) : AttachedClauseII S W := by
  let t (j : ℕ) := insert (0 : ℝ) (LBall.radius '' {A ∈ W | A.label.generation < j})
  let b (j : ℕ) := sSup (t j)
  have ht (j : ℕ) : BddAbove (t j) := by
    refine ⟨Rcap, ?_⟩
    rintro u (hu | ⟨A, hA, rfl⟩)
    · rwa [hu]
    · exact hcap A hA.1
  have h0 (j : ℕ) : 0 ≤ b j := le_csSup (ht j) (mem_insert _ _)
  have hbudget (R : LBall d) (hR : R ∈ W) : b R.label.generation ≤ gHole S * R.radius := by
    apply csSup_le ⟨0, mem_insert _ _⟩
    rintro u (hu | ⟨A, hA, rfl⟩)
    · rw [hu]
      exact mul_nonneg hg0 (hpos R hR).le
    · exact hgap A hA.1 R hR hA.2
  have hmono : Monotone b := by
    intro i j hij
    apply csSup_le ⟨0, mem_insert _ _⟩
    rintro u (hu | ⟨A, hA, rfl⟩)
    · rw [hu]
      exact h0 j
    · exact le_csSup (ht j) (mem_insert_of_mem _ ⟨A, ⟨hA.1, hA.2.trans_le hij⟩, rfl⟩)
  have hpay (j : ℕ) (A : LBall d) (hA : A ∈ W) (he : A.label.generation = j) :
      2 * A.radius ≤ 3 * (b (j + 1) - b j) := by
    have h₁ : A.radius ≤ b (j + 1) :=
      le_csSup (ht _) (mem_insert_of_mem _ ⟨A, ⟨hA, he ▸ Nat.lt_succ_self j⟩, rfl⟩)
    have h₂ := hbudget A hA
    rw [he] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hg (hpos A hA).le
    linarith only [h₁, h₂, h₃, hpos A hA]
  obtain ⟨F, hF⟩ := componentFamily_at_zero hd hgen hpos hI hsep hmono hpay
  have hzero : upperFamily W 0 = W := by ext A; exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _⟩⟩
  have hcover : (⋃ R, ⋃ (_ : rootAt W 0 R), F R) = ballsUnion W := hF.cover.trans (congrArg ballsUnion hzero)
  have hparts (R : LBall d) (hR : rootAt W 0 R) :
      F R ⊆ ballsUnion W := hcover ▸ subset_biUnion_of_mem (u := F) hR
  have hsepF (R R' : LBall d) (hR : rootAt W 0 R) (hR' : rootAt W 0 R') (hne : R ≠ R')
      (x : Vec d) (hx : x ∈ F R) (y : Vec d) (hy : y ∈ F R') :
      1.2 * min R.radius R'.radius ≤ vecEuclideanNorm (x - y) :=
    hF.sep hpos h0 hg hbudget hgap hR hR' hne hx hy
  have hdis (R R' : LBall d) (hR : rootAt W 0 R) (hR' : rootAt W 0 R') (hne : R ≠ R') :
      Disjoint (F R) (F R') := by
    apply disjoint_left.2
    intro x hx hx'
    have hh := hsepF R R' hR hR' hne x hx x hx'
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hh
    have hh' : 0 < min R.radius R'.radius := lt_min (hpos _ hR.1) (hpos _ hR'.1)
    linarith only [hh, hh']
  have heq (x : Vec d) (R : LBall d) (hR : rootAt W 0 R) (hx : x ∈ F R) :
      connectedComponentIn (ballsUnion W) x = F R := by
    refine Subset.antisymm ?_ ((hF.connected R hR).subset_connectedComponentIn hx (hparts R hR))
    let U := ⋃ R', ⋃ (_ : rootAt W 0 R' ∧ R ≠ R'), F R'
    have hU : IsOpen U := isOpen_iUnion fun R' => isOpen_iUnion fun hR' => hF.isOpen _ hR'.1
    have hdis' : Disjoint (F R) U := by
      apply disjoint_left.2
      intro z hz hzU
      obtain ⟨R', hr, hzR'⟩ := mem_iUnion₂.mp hzU
      exact (disjoint_left.mp (hdis R R' hR hr.1 hr.2)) hz hzR'
    have hsub : connectedComponentIn (ballsUnion W) x ⊆ F R ∪ U := by
      intro z hz
      have hz' := connectedComponentIn_subset (ballsUnion W) x hz
      rw [← hcover] at hz'
      obtain ⟨R', hr, hzR'⟩ := mem_iUnion₂.mp hz'
      by_cases he : R = R'
      · exact Or.inl (he ▸ hzR')
      · exact Or.inr (mem_iUnion₂_of_mem ⟨hr, he⟩ hzR')
    have hh := isPreconnected_connectedComponentIn.subset_or_subset (hF.isOpen R hR) hU hdis' hsub
    exact hh.elim id (fun h => ((disjoint_left.mp hdis') hx
      (h (mem_connectedComponentIn (hparts R hR hx)))).elim)
  have hroot (D : Set (Vec d)) (hD : D ∈ components (ballsUnion W)) :
      ∃ R, rootAt W 0 R ∧ D = F R := by
    obtain ⟨x, hx, rfl⟩ := hD
    rw [← hcover] at hx
    obtain ⟨R, hR, hxR⟩ := mem_iUnion₂.mp hx
    exact ⟨R, hR, heq x R hR hxR⟩
  have huniq (R : LBall d) (hR : rootAt W 0 R) (A : LBall d) (hA : IsRootIn W (F R) A) :
      A = R := by
    by_contra hne
    have hA' : rootAt W 0 A := ⟨hA.1, hA.2.1, Nat.zero_le _⟩
    have hx := center_mem_ball A (hpos _ hA.1)
    exact (disjoint_left.mp (hdis A R hA' hR hne)) (hF.root_subset _ hA' hx) (hA.2.2 hx)
  constructor
  · intro D hD
    obtain ⟨R, hR, rfl⟩ := hroot D hD
    refine ⟨⟨R, ⟨hR.1, hR.2.1, hF.root_subset R hR⟩, huniq R hR⟩, ?_⟩
    intro A hA
    rw [huniq R hR A hA]
    intro x hx
    have hbound := hF.bound R hR hx
    have hS : gHole S ≤ Real.sqrt (gHole S) := (Real.le_sqrt hg0 hg0).2 (by
      rw [pow_two]
      exact mul_le_of_le_one_right hg0 (by linarith only [hg]))
    have hh := mul_le_mul_of_nonneg_right hS (hpos _ hR.1).le
    have hnn := mul_nonneg (Real.sqrt_nonneg (gHole S)) (hpos _ hR.1).le
    exact (show vecEuclideanNorm (x - R.center) < _ from hbound).trans_le (by
      linarith only [h0 0, hbudget _ hR.1, hh, hnn])
  · intro D hD D' hD' hne R R' hR hR' x hx y hy
    obtain ⟨A, hA, rfl⟩ := hroot D hD
    obtain ⟨A', hA', rfl⟩ := hroot D' hD'
    rw [huniq A hA R hR, huniq A' hA' R' hR']
    exact hsepF A A' hA hA' (fun he => hne (congrArg F he)) x hx y hy

end IsotropicDrift.Construction

end
