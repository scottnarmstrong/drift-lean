/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.GaugeSens.MarkedRadii
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The marked closure of a hierarchy

Closedness, displacement, and clearance of unmarked labels (Section 10).
-/

public section

open PDE Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d n : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
  {H : Set (Label d)} {seed : Set (Vec d)}

private theorem dist_triangle (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact vecEuclideanNorm_add_le _ _

private theorem isClosed_labelUnion (hH : IsAdmissibleHierarchy S n H)
    {A : Set (Label d)} (hA : A ⊆ H) :
    IsClosed (⋃ β ∈ A, closedEBall β.center (12 * (cRad d * β.radius))) := by
  have hc : ∀ β : A, IsClosed (closedEBall β.val.center (12 * (cRad d * β.val.radius))) :=
    fun β => isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hlf : LocallyFinite (fun β : A =>
      closedEBall β.val.center (12 * (cRad d * β.val.radius))) := by
    intro x
    let B := 12 * (gammaStar S * S.r n)
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
    have hf := hH.1.2 (Metric.closedBall x (B + 1)) Metric.isBounded_closedBall
    apply hf.of_injOn (f := fun β : A => β.val)
    · rintro β ⟨y, hy, hyx⟩
      refine ⟨hA β.property, Metric.mem_closedBall.mpr ?_⟩
      have hyb : ‖β.val.center - y‖ ≤ B := by
        apply (norm_le_vecEuclideanNorm _).trans
        rw [vecEuclideanNorm_sub_comm]
        exact (show vecEuclideanNorm (y - β.val.center) ≤ _ from hy).trans
          (mul_le_mul_of_nonneg_left (expandedRadius_le_stage_of_mem hH (hA β.property))
            (by norm_num))
      have hyx := Metric.mem_ball.mp hyx
      rw [dist_eq_norm] at hyx ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hyb hyx.le)
    · exact fun _ _ _ _ he => Subtype.ext he
  have he : (⋃ β ∈ A, closedEBall β.center (12 * (cRad d * β.radius))) =
      ⋃ β : A, closedEBall β.val.center (12 * (cRad d * β.val.radius)) := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [he]
  exact hlf.isClosed_iUnion hc

private theorem isClosed_steps (hH : IsAdmissibleHierarchy S n H) (hs : IsClosed seed)
    (j : ℕ) : IsClosed (markedClosureSteps H seed n j) := by
  induction j with
  | zero => exact hs
  | succ j ih =>
    rw [markedClosureSteps]
    exact ih.union (isClosed_labelUnion hH fun _ h => h.1)

private theorem steps_mono : Monotone (markedClosureSteps H seed n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [markedClosureSteps]
  exact subset_union_left

private theorem marked_subset_closure {β : Label d} (hβ : β ∈ markedLabels H n seed) :
    closedEBall β.center (12 * (cRad d * β.radius)) ⊆ markedClosure H n seed := by
  obtain ⟨hH, h9, hn, hinter⟩ := hβ
  refine Subset.trans ?_ (steps_mono (show n - β.generation + 1 ≤ n + 1 - 9 by omega))
  rw [markedClosureSteps]
  apply subset_union_right.trans'
  refine subset_iUnion_of_subset β (subset_iUnion_of_subset ?_ Subset.rfl)
  exact ⟨hH, by omega, by omega, hinter⟩

private theorem step_trace (hH : IsAdmissibleHierarchy S n H) (j : ℕ)
    {x : Vec d} (hx : x ∈ markedClosureSteps H seed n (j + 1)) :
    ∃ y ∈ markedClosureSteps H seed n j,
      vecEuclideanNorm (x - y) ≤ 36 * markedMaxRadius H (n - j) := by
  rw [markedClosureSteps] at hx
  rcases hx with hx | hx
  · refine ⟨x, hx, ?_⟩
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (by norm_num) (markedMaxRadius_nonneg hH _)
  · obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    obtain ⟨hβH, _, hβgen, z, hzβ, hz⟩ := hβ
    have hβmax := expandedRadius_le_markedMaxRadius hH hβH
    rw [hβgen] at hβmax
    refine ⟨z, hz, (dist_triangle x β.center z).trans ?_⟩
    rw [vecEuclideanNorm_sub_comm β.center z]
    change vecEuclideanNorm (x - β.center) ≤ _ at hxβ
    change vecEuclideanNorm (z - β.center) ≤ _ at hzβ
    linarith only [hxβ, hzβ, hβmax]

private theorem steps_trace (hH : IsAdmissibleHierarchy S n H) {j t : ℕ}
    (hjt : j ≤ t) (ht : t ≤ n + 1 - 9) {x : Vec d}
    (hx : x ∈ markedClosureSteps H seed n t) :
    ∃ y ∈ markedClosureSteps H seed n j,
      vecEuclideanNorm (x - y) ≤ 36 * ∑ k ∈ Finset.Ico (n + 1 - t) (n + 1 - j), markedMaxRadius H k := by
  induction t, hjt using Nat.le_induction generalizing x with
  | base =>
    exact ⟨x, hx, by simp [vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)]⟩
  | succ t hjt ih =>
    obtain ⟨y, hy, hxy⟩ := step_trace hH t hx
    obtain ⟨z, hz, hyz⟩ := ih (by omega) hy
    refine ⟨z, hz, (dist_triangle x y z).trans ?_⟩
    rw [show n + 1 - (t + 1) = n - t by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show n - t < n + 1 - j by omega),
      show n - t + 1 = n + 1 - t by omega]
    linarith only [hxy, hyz]

private theorem unmarked_at_own_step (hH : IsAdmissibleHierarchy S n H)
    (hsep : 24 * cRad d ≤ K.rSep) {β : Label d} (hβ : β ∈ H \ markedLabels H n seed)
    {y : Vec d} (hy : y ∈ markedClosureSteps H seed n (n - β.generation + 1)) :
    24 * (cRad d * β.radius) ≤ vecEuclideanNorm (β.center - y) := by
  obtain ⟨hβpos, hβ9, hβn⟩ := hH.1.1 β hβ.1
  have hun : ¬ (closedEBall β.center (24 * (cRad d * β.radius)) ∩
      markedClosureSteps H seed n (n - β.generation)).Nonempty :=
    fun h => hβ.2 ⟨hβ.1, hβ9, hβn, h⟩
  rw [markedClosureSteps, show n - (n - β.generation) = β.generation by omega] at hy
  rw [vecEuclideanNorm_sub_comm]
  rcases hy with hy | hy
  · exact le_of_not_ge fun h => hun ⟨y, h, hy⟩
  · obtain ⟨γ, ⟨hγ, _, hgen, hinter⟩, hyγ⟩ := mem_iUnion₂.mp hy
    have hne : β ≠ γ := by
      rintro rfl
      exact hun hinter
    have hs := (mul_le_mul_of_nonneg_right hsep (add_nonneg hβpos.le (hH.1.1 γ hγ).1.le)).trans
      (hH.2.1 β hβ.1 γ hγ hne hgen.symm)
    have ht := dist_triangle β.center y γ.center
    rw [vecEuclideanNorm_sub_comm β.center y] at ht
    change vecEuclideanNorm (y - γ.center) ≤ _ at hyγ
    have hnon := mul_nonneg (cRad_pos d).le (hH.1.1 γ hγ).1.le
    rw [mul_add, mul_assoc, mul_assoc] at hs
    linarith only [hs, ht, hyγ, hnon]

private theorem clear_unmarked (hH : IsAdmissibleHierarchy S n H)
    (hsep : 24 * cRad d ≤ K.rSep)
    {g : ℝ} (hg : 0 ≤ g) (hgs : g < 1 / 72)
    (hgap : ∀ a ∈ H, ∀ b ∈ H, (a : Label d).generation < b.generation →
      cRad d * a.radius ≤ g * (cRad d * b.radius))
    (β : Label d) (hβ : β ∈ H \ markedLabels H n seed) :
    ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center (markedClosure H n seed) := by
  obtain ⟨hβpos, hβ9, hβn⟩ := hH.1.1 β hβ.1
  let a := cRad d * β.radius
  let B := 36 * ∑ k ∈ Finset.Ico 9 β.generation, markedMaxRadius H k
  have ha : 0 < a := mul_pos (cRad_pos d) hβpos
  have hB : B < a := calc
    B ≤ 36 * (2 * g * a) := mul_le_mul_of_nonneg_left
      (sum_markedMaxRadius_le hH hg (by linarith only [hgs]) hgap β.generation hβ.1 le_rfl) (by norm_num)
    _ = (72 * g) * a := by ring
    _ < a := (mul_lt_mul_of_pos_right (show 72 * g < 1 by linarith only [hgs]) ha).trans_eq (one_mul a)
  have hn : 0 ≤ 23 * a := by positivity
  apply lt_of_lt_of_le (b := ENNReal.ofReal (24 * a - B))
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).mpr (by linarith only [hB]))
  refine le_iInf fun x => le_iInf fun hx => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨y, hy, hxy⟩ := steps_trace hH (j := n - β.generation + 1)
    (t := n + 1 - 9) (by omega) le_rfl hx
  rw [show n + 1 - (n + 1 - 9) = 9 by omega,
    show n + 1 - (n - β.generation + 1) = β.generation by omega] at hxy
  have hy' := unmarked_at_own_step hH hsep hβ hy
  have ht := dist_triangle β.center x y
  change vecEuclideanNorm (x - y) ≤ B at hxy
  change 24 * a ≤ _ at hy'
  linarith only [hy', ht, hxy]

/-- The marked closure `F(Σ)` is closed, lies within the stated distance of `Σ`, and
clears every unmarked label. Its restriction to a cube gives (S1) for labels with closed
`9 r̂`-balls in the cube (Section 10, Section 12). -/
theorem marked_closure_props (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ seed : Set (PDE.Vec d), IsClosed seed →
    let F := markedClosure H n seed
    let M := markedLabels H n seed
    IsClosed F ∧ seed ⊆ F ∧
    (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
    (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
    (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
    ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
      let W := cube x R
      (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
      (∀ β ∈ (I : Set (Label d)) ∩ M,
        closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
      (∀ β ∈ (I : Set (Label d)) \ M,
        closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W)) := by
  have hsep : ForHierarchyScales d fun K _ _ => 24 * cRad d ≤ K.rSep :=
    forHierarchyScales_of_threshold (24 * cRad d) fun _ h _ _ _ => ⟨0, fun _ _ => h⟩
  refine (((hierarchy_separation hd).and (holeScale_small (show (0 : ℝ) < 1 / 72 by norm_num))).and
    hsep).mono ?_
  intro K α S ⟨⟨hgap, hg, _⟩, hsep⟩ n H hH seed hs
  have hg0 : 0 ≤ gHole S := by
    unfold gHole
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cRad_pos d).le)
      ((cRad_pos d).trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
        (cRad_lt_mAttach_pow_lt_cAttach hd).2)).le) (gammaStar_pos S).le
  have hgap' (a : Label d) (ha : a ∈ H) (b : Label d) (hb : b ∈ H)
      (hab : a.generation < b.generation) : cRad d * a.radius ≤ gHole S * (cRad d * b.radius) := by
    have hA : 1 ≤ 2 * cRad d * cAttach d := by
      have hr : 1 ≤ cRad d := by
        unfold cRad
        linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
      have hc := hr.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.le.trans
        (cRad_lt_mAttach_pow_lt_cAttach hd).2.le)
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hr]) hc
    have hh := (hgap n H hH 1 le_rfl hA (nominalList H) (nominalList_isRescaledList hH.1)).1
      ⟨a, a.center, a.radius⟩ ⟨a, ha, rfl⟩ ⟨b, b.center, b.radius⟩ ⟨b, hb, rfl⟩ hab
    convert mul_le_mul_of_nonneg_left hh (cRad_pos d).le using 1
    change gHole S * (cRad d * b.radius) = cRad d * (gHole S * b.radius)
    ring
  have hclear := clear_unmarked hH hsep hg0 hg hgap' (seed := seed)
  refine ⟨isClosed_steps hH hs _, steps_mono (Nat.zero_le _), ?_, hclear,
    fun _ => marked_subset_closure, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := steps_trace hH (j := 0) (t := n + 1 - 9) (Nat.zero_le _) le_rfl hx
    have hsum : Finset.Ico (n + 1 - (n + 1 - 9)) (n + 1 - 0) = Finset.Icc 9 n := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hsum] at hxy
    have hyseed : y ∈ seed := hy
    have hdist : eucInfDist x seed ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) :=
      iInf_le_of_le y (iInf_le_of_le hyseed le_rfl)
    exact hdist.trans (ENNReal.ofReal_le_ofReal hxy)
  · intro x R _ I hI W hIball
    constructor
    · rintro β ⟨hβI, hβm⟩ y hy
      have hW := hIball β hβI hy
      refine ⟨⟨marked_subset_closure hβm ?_, subset_closure hW⟩, hW⟩
      have hp := mul_pos (cRad_pos d) (hH.1.1 β (hI hβI)).1
      exact (show vecEuclideanNorm (y - β.center) ≤ _ from hy).trans (by linarith only [hp])
    · rintro β ⟨hβI, hβu⟩ y hy
      refine ⟨hIball β hβI hy, fun h => ?_⟩
      have hu := hclear β ⟨hI hβI, hβu⟩
      apply not_lt_of_ge _ hu
      have hdist : eucInfDist β.center (markedClosure H n seed) ≤
          ENNReal.ofReal (vecEuclideanNorm (β.center - y)) :=
        iInf_le_of_le y (iInf_le_of_le h.1 le_rfl)
      refine hdist.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [vecEuclideanNorm_sub_comm]
      have hp := mul_pos (cRad_pos d) (hH.1.1 β (hI hβI)).1
      exact (show vecEuclideanNorm (y - β.center) ≤ _ from hy).trans (by linarith only [hp])

end IsotropicDrift.Construction

end
