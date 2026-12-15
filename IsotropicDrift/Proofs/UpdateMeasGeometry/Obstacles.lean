/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Families
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.LabelTracking
import IsotropicDrift.Proofs.Enlargement.Measurability
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Measurable
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Construction.HierarchyFacts

/-!
# Listings of the retained balls and of the removed sets (Section 7; Section 11)

For a random admissible hierarchy `H ω` which is measurable for the configuration σ-algebra, the
retained balls of the fixed obstacles (`p.fixed`(f), Borel in the list) and the balls of the
phases `𝒲_0, …, 𝒲_7` (`p.enlargement`(d)) are listed random families, at all large scales.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

universe u

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
  {S : ScaleParameters K α}

/-- An admissible hierarchy at stage `n` is one at every later stage. -/
theorem admissibleHierarchy_mono_stage {n m : ℕ} {H : Set (Label d)}
    (h : IsAdmissibleHierarchy S n H) (hnm : n ≤ m) : IsAdmissibleHierarchy S m H :=
  ⟨⟨fun β hβ => ⟨(h.1.1 β hβ).1, (h.1.1 β hβ).2.1, (h.1.1 β hβ).2.2.trans hnm⟩, h.1.2⟩, h.2⟩

/-- A random admissible hierarchy which is `configSigma`-measurable is listed. -/
theorem hasMeasListing_hierarchy {n : ℕ} {H : Ω → Set (Label d)}
    (hH : ∀ ω, IsAdmissibleHierarchy S n (H ω))
    (hm : Measurable[_, configSigma (Label d)] H) : HasMeasListing H :=
  hasMeasListing_labels hm fun ω => (hH ω).1.2

/-- The nominal list of a listed random family of labels is listed. -/
theorem hasMeasListing_nominalList {H : Ω → Set (Label d)} (h : HasMeasListing H) :
    HasMeasListing (fun ω => nominalList (H ω)) :=
  h.image (g := fun β => (⟨β, β.center, β.radius⟩ : LBall d))
    (measurable_lballMk measurable_id measurable_labelCenter measurable_labelRadius)

/-- The list of the holes of a listed random family of labels is listed. -/
theorem hasMeasListing_holeList {H : Ω → Set (Label d)} (h : HasMeasListing H) :
    HasMeasListing (fun ω => holeList (H ω)) :=
  h.image (g := fun β => (⟨β, β.center, 1.2 * (cRad d * β.radius)⟩ : LBall d))
    (measurable_lballMk measurable_id measurable_labelCenter
      ((measurable_labelRadius.const_mul (cRad d)).const_mul 1.2))

private theorem rescaling_bounds (hd : 3 ≤ d) :
    (1 : ℝ) ≤ 2 * cAttach d ∧ 1 ≤ 1.2 * cRad d ∧ 1.2 * cRad d ≤ 2 * cAttach d := by
  have h1 : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have h2 : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (show (0 : ℝ) ≤ 12 by norm_num) d]
  refine ⟨by linarith only [h1, h2], by linarith only [h2], by linarith only [h1, h2]⟩

/-- The retained balls of the hole obstacle of an admissible hierarchy have positive radius. -/
theorem holeObstacle_radius_pos (hd : 3 ≤ d) {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) :
    ∀ B ∈ obstacleBalls 2.50 (holeList H), 0 < B.radius := fun _ hB =>
  retained_member_pos hd hH (holeList_isRescaledList hH.1) (by norm_num) le_rfl hB

/-- **The retained balls of a random fixed obstacle are listed** (`p.fixed`(f)). -/
theorem hasMeasListing_obstacleBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω] (n : ℕ) (A t : ℝ),
      1 ≤ A → A ≤ 2 * cAttach d → 1.05 ≤ t → t ≤ 2.50 →
      ∀ (H : Ω → Set (Label d)) (L : Ω → Set (LBall d)),
        (∀ ω, IsAdmissibleHierarchy S n (H ω)) → (∀ ω, IsRescaledList (H ω) A (L ω)) →
        Measurable[_, configSigma (LBall d)] L →
        HasMeasListing (fun ω => obstacleBalls t (L ω)) := by
  have hg : ForHierarchyScales d fun K α S =>
      100 * (cRad d * cAttach d) ≤ K.rSep ∧ 100 ≤ K.tau α * S.mBase ∧
        0 < gHole S ∧ 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1 :=
    forHierarchyScales_fixed_geometry fun _ _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  refine ((fixed_measurable hd).and hg).mono fun K α S h Ω _ n A t hA hA' ht ht' H L hH hL hm => ?_
  obtain ⟨hmeas, hsep, hbase, hgpos, hgs⟩ := h
  let f : Ω → {L : Set (LBall d) // ∃ H, IsAdmissibleHierarchy S n H ∧ IsRescaledList H A L} :=
    fun ω => ⟨L ω, H ω, hH ω, hL ω⟩
  have hf : @Measurable Ω _ _ (MeasurableSpace.comap Subtype.val (configSigma (LBall d))) f :=
    measurable_comap_iff.2 hm
  have hW : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d))
      (fun ω => obstacleBalls t (L ω)) := (hmeas n A t hA hA' ht ht').comp hf
  refine hasMeasListing_lballs (H := H) hW (fun ω => (hH ω).1.2)
    (fun ω B hB => (retained_member_bounds hd (hH ω) (hL ω) hA' ht ht' hB).1) fun ω => ?_
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hl
  exact congrArg Retained.ball (retained_label_injOn hd (hH ω) (hL ω) hA' ht ht' hsep hbase hgpos
    hgs hP hQ hl)

/-- **The retained balls of the old obstacle and of the hole obstacle are listed.** -/
theorem hasMeasListing_oldObstacle_holeObstacle (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      HasMeasListing (fun ω => obstacleBalls 2.50 (nominalList (H ω))) ∧
        HasMeasListing (fun ω => obstacleBalls 2.50 (holeList (H ω))) := by
  refine (hasMeasListing_obstacleBalls hd).mono fun K α S h Ω _ n H hH hm => ?_
  have hl := hasMeasListing_hierarchy hH hm
  obtain ⟨h1, h2, h3⟩ := rescaling_bounds hd
  constructor
  · exact h n 1 2.50 le_rfl h1 (by norm_num) le_rfl H (fun ω => nominalList (H ω)) hH
      (fun ω => nominalList_isRescaledList (hH ω).1)
      (hasMeasListing_nominalList hl).measurable_configSigma
  · exact h n (1.2 * cRad d) 2.50 h2 h3 (by norm_num) le_rfl H (fun ω => holeList (H ω)) hH
      (fun ω => holeList_isRescaledList (hH ω).1)
      (hasMeasListing_holeList hl).measurable_configSigma

/-- **The balls of `𝒲_i` are listed** (`p.enlargement`(d)). -/
theorem hasMeasListing_wBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S (n + 1) (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      ∀ i : Fin 8, HasMeasListing (fun ω => wBalls n (H ω) i) := by
  refine (enlargement_measurable hd).mono fun K α S h Ω _ n H hH hm i => ?_
  let f : Ω → {H : Set (Label d) // IsAdmissibleHierarchy S (n + 1) H} := fun ω => ⟨H ω, hH ω⟩
  have hf : @Measurable Ω _ _ (MeasurableSpace.comap Subtype.val (configSigma (Label d))) f :=
    measurable_comap_iff.2 hm
  have hW : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d))
      (fun ω => wBalls n (H ω) i) := (h n i).comp hf
  exact hasMeasListing_lballs (H := H) hW (fun ω => (hH ω).1.2)
    (fun ω B hB => (wBalls_label_mem_radius_lower (fun β hβ => ((hH ω).1.1 β hβ).1) n i B hB).1)
    fun ω => injOn_label_wBalls (H ω) n i

/-- The empty family is listed. -/
theorem hasMeasListing_empty {Z : Type*} [MeasurableSpace Z] [Nonempty Z] :
    HasMeasListing (fun _ : Ω => (∅ : Set Z)) := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact ⟨fun _ _ => z, fun _ => ∅, fun _ => measurable_const, fun _ => by simp, fun _ => by simp,
    fun _ => image_empty _⟩

/-- **The balls of the increasing removed set `𝒰_n` are listed.** -/
theorem hasMeasListing_removedBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      HasMeasListing (fun ω => removedBalls (H ω) n) := by
  refine (hasMeasListing_wBalls hd).mono fun K α S h Ω _ n H hH hm => ?_
  cases n with
  | zero => exact hasMeasListing_empty
  | succ n => exact h n H hH hm 7

/-- **The retained-ball labels of the old obstacle** `𝒦(ℋ)` (the input of the lifts). -/
theorem hasMeasListing_oldBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      HasMeasListing (fun ω => oldBalls p (H ω)) := by
  refine (hasMeasListing_oldObstacle_holeObstacle hd).mono fun K α S h Ω _ p n H hH hm => ?_
  exact (h n H hH hm).1.image measurable_lballToLabel

/-- **The retained-ball labels of the hole obstacle.** -/
theorem hasMeasListing_holeBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      HasMeasListing (fun ω => holeBalls p (H ω)) := by
  refine (hasMeasListing_oldObstacle_holeObstacle hd).mono fun K α S h Ω _ p n H hH hm => ?_
  exact (h n H hH hm).2.image measurable_lballToLabel

/-- **The labels of the balls of `𝒲_i`** built on a hierarchy at stage `n + 1`. -/
theorem hasMeasListing_dilatedBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S (n + 1) (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      ∀ i : Fin 8, HasMeasListing (fun ω => dilatedBalls p n (H ω) i) := by
  refine (hasMeasListing_wBalls hd).mono fun K α S h Ω _ p n H hH hm i => ?_
  exact (h n H hH hm i).image measurable_lballToLabel

/-- **All the ball families of the update** for a random hierarchy at stage `n` (used as a
hierarchy at stage `n + 1` for the sweeps, Section 11): the labels, the retained labels of the old
and of the hole obstacle, the retained balls with their labels, and the balls of `𝒲_i`. -/
theorem hasMeasListing_updateBalls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      HasMeasListing H ∧ HasMeasListing (fun ω => oldBalls p (H ω)) ∧
        HasMeasListing (fun ω => holeBalls p (H ω)) ∧
        HasMeasListing (fun ω => obstacleBalls 2.50 (nominalList (H ω))) ∧
        HasMeasListing (fun ω => obstacleBalls 2.50 (holeList (H ω))) ∧
        (∀ i : Fin 8, HasMeasListing (fun ω => dilatedBalls p n (H ω) i)) ∧
        HasMeasListing (fun ω => removedBalls (H ω) n) := by
  refine ((hasMeasListing_oldObstacle_holeObstacle hd).and
    ((hasMeasListing_dilatedBalls hd).and (hasMeasListing_removedBalls hd))).mono
    fun K α S h Ω _ p n H hH hm => ?_
  obtain ⟨hob, hdil, hrem⟩ := h
  have ho := hob n H hH hm
  exact ⟨hasMeasListing_hierarchy hH hm, ho.1.image measurable_lballToLabel,
    ho.2.image measurable_lballToLabel, ho.1, ho.2,
    hdil p n H (fun ω => admissibleHierarchy_mono_stage (hH ω) n.le_succ) hm, hrem n H hH hm⟩

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
