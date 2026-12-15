/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Weights
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Foundations.FacesCore.Ramp
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Sampling family for the cube trial

The detector condition, same-generation separation and lower-generation
radius bounds give the cutoffs of Section 8.
-/

public section

open Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction Flattening

variable {d : ℕ}

private theorem closedEBall_eq (z : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    closedEBall z r = euclideanClosedBall z r := by
  ext x
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm

private theorem closure_ball_subset_closedBall (z : Vec d) (r : ℝ) :
    closure (euclideanBall z r) ⊆ euclideanClosedBall z r :=
  closure_minimal (euclideanBall_subset_euclideanClosedBall z r) (isClosed_euclideanClosedBall z r)

private theorem rescaled_centered_list {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hI : I ⊆ H) {A : ℝ} (hA : 1 ≤ A) :
    IsRescaledList H A ((fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) '' I) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
    exact congrArg (fun b : Label d => (⟨b, b.center, A * b.radius⟩ : LBall d)) he
  · rintro _ ⟨β, hb, rfl⟩
    have hp := (hH.1.1 β (hI hb)).1.le
    refine ⟨hI hb, le_mul_of_one_le_left hp hA, le_rfl, ?_⟩
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
    exact mul_nonneg (zero_le_one.trans hA) hp

private theorem finite_labels_in_cube {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hI : I ⊆ H) (hsep : 0 < K.rSep) {y : Vec d} {h : ℝ} (hh : 0 < h)
    (hD : ∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube y h) : I.Finite := by
  have hub : Bornology.IsBounded (cube y h) := by
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball
  apply (hH.1.2 _ hub).subset
  intro β hb
  refine ⟨hI hb, hD β hb ?_⟩
  have hr := (hH.1.1 β (hI hb)).1
  change vecEuclideanNorm (β.center - β.center) < K.rSep * β.radius
  rw [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
  exact mul_pos hsep hr

private theorem meetingRadius_le_of_bound {L : Set (LBall d)} {s : ℝ}
    (hs : ∀ B ∈ L, B.radius ≤ s) :
    meetingRadius (ballsOfList L) (univ : Set (Vec d)) ≤ ENNReal.ofReal s := by
  apply iSup₂_le
  rintro _ ⟨B, hB, rfl⟩
  exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (hs B hB)

/-- The label-indexed sampling family from Section 8.
The bound `16/(8 r̂)` is the ramp slope and the support lies inside `B_{7 r̂}`. -/
theorem exists_faceSamplingFamily (hd : 3 ≤ d) :
    ForHierarchyScales d fun K _ S => ∀ (n : ℕ) (H I : Set (Label d)),
      IsAdmissibleHierarchy S n H → I ⊆ H → ∀ (y : Vec d) (h : ℝ), 0 < h →
      (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube y h) →
      ∃ A : SamplingFamily d I (cube y h) 16, Nonempty (Fintype I) ∧
        ∀ b : I, A.center b = b.val.center ∧ A.radius b = 8 * (cRad d * b.val.radius) ∧
          A.generation b = b.val.generation ∧
          A.core b = eBall b.val.center (6 * (cRad d * b.val.radius)) ∧
          tsupport (A.cutoff b) ⊆ eBall b.val.center (7 * (cRad d * b.val.radius)) := by
  let Amax : ℝ := 2 * cRad d * cAttach d
  let A₀ : ℝ := 8 * cRad d
  have h4 : 4 ≤ cRad d := by
    unfold cRad
    have hp : 0 ≤ (12 : ℝ) ^ d := by positivity
    linarith only [hp]
  have hc : 1 ≤ cRad d := (by norm_num : (1 : ℝ) ≤ 4).trans h4
  have hattach : 4 ≤ cAttach d := by
    have hp := cRad_lt_mAttach_pow_lt_cAttach hd
    exact h4.trans (hp.1.trans hp.2).le
  have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith only [hc]
  have hA : A₀ ≤ Amax := by
    dsimp [A₀, Amax]
    rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_right_comm (2 : ℝ) 4]
    exact mul_le_mul_of_nonneg_left hattach (by positivity)
  apply forHierarchyScales_of_threshold (90001 * Amax + Amax)
  intro K hsep α hα _
  have hsep' : Amax ≤ K.rSep := (le_add_of_nonneg_left (by positivity)).trans hsep
  have hsep₀ : A₀ < K.rSep := by
    have hp : 1 ≤ Amax := hA₀.trans hA
    have ht : Amax < 90001 * Amax + Amax := by linarith only [hp]
    exact hA.trans_lt (ht.trans_le hsep)
  obtain ⟨Np, hp⟩ := quotient_paid_threshold hd hα hsep
  obtain ⟨Ns, hs⟩ := hierarchy_separation_threshold hd hsep' (α := α)
  obtain ⟨Ng, hg⟩ := holeScale_small_threshold K α hα (show (0 : ℝ) < 0.07 / 8 by norm_num)
  refine ⟨max Np (max Ns Ng), ?_⟩
  intro S hS n H I hH hI y h hh hD
  have hpS := hp S ((le_max_left _ _).trans hS) n H hH
  have hsS := hs S ((le_max_left Ns Ng).trans ((le_max_right _ _).trans hS)) n H hH
  have hgS := (hg S ((le_max_right Ns Ng).trans ((le_max_right _ _).trans hS))).1
  classical
  have hsepPos : 0 < K.rSep := (zero_lt_one.trans_le hA₀).trans hsep₀
  have hfin := finite_labels_in_cube hH hI hsepPos hh hD
  let instI : Fintype I := hfin.fintype
  let hat (b : I) := cRad d * b.val.radius
  have hhat (b : I) : 0 < hat b := mul_pos (zero_lt_one.trans_le hc) (hH.1.1 _ (hI b.property)).1
  let L (b : I) : Set (LBall d) :=
    (fun a : Label d => (⟨a, a.center, A₀ * a.radius⟩ : LBall d)) '' {a ∈ I | a.generation < b.val.generation}
  let F (b : I) := ballsOfList (L b)
  let ζ (b : I) := faceRamp (F b) b.val.center (hat b)
  have hR (b : I) : meetingRadius (F b) (univ : Set (Vec d)) ≤ ENNReal.ofReal (0.07 * hat b) := by
    apply meetingRadius_le_of_bound
    rintro _ ⟨a, ha, rfl⟩
    let Lall := (fun a : Label d => (⟨a, a.center, A₀ * a.radius⟩ : LBall d)) '' I
    have h := (hsS A₀ hA₀ hA Lall (rescaled_centered_list hH hI hA₀)).1
      _ ⟨a, ha.1, rfl⟩ _ ⟨b.val, b.property, rfl⟩ ha.2
    change A₀ * a.radius ≤ gHole S * (A₀ * b.val.radius) at h
    change A₀ * a.radius ≤ 0.07 * hat b
    refine h.trans ?_
    calc
      _ ≤ (0.07 / 8) * (A₀ * b.val.radius) :=
        mul_le_mul_of_nonneg_right hgS.le (mul_nonneg (zero_le_one.trans hA₀)
          (hH.1.1 _ (hI b.property)).1.le)
      _ = _ := by dsimp [A₀, hat]; ring
  have hF (b : I) : IsLocallyFiniteBalls (F b) := by
    have hi : {a ∈ I | a.generation < b.val.generation}.Finite :=
      hfin.subset fun _ ha => ha.1
    intro E _
    exact ((hi.image _).image _).subset fun _ ha => ha.1
  have hζ (b : I) : tsupport (ζ b) ⊆ closedEBall b.val.center (6.7 * hat b) := by
    apply faceRamp_tsupport_subset _ (hhat b) (hR b)
    intro x z P hP hR'
    exact (hpS A₀ hA₀ hA (L b)
      (rescaled_centered_list hH (fun a ha => hI ha.1) hA₀) univ x z P hP
      (fun _ _ => mem_univ _)).1 hR'
  have h7 (b : I) : tsupport (ζ b) ⊆ eBall b.val.center (7 * hat b) := by
    intro x hx
    have hx' : vecEuclideanNorm (x - b.val.center) ≤ 6.7 * hat b := hζ b hx
    exact hx'.trans_lt (by linarith only [hhat b])
  have hball (b : I) : closure (euclideanBall b.val.center (8 * hat b)) ⊆ cube y h := by
    intro x hx
    apply hD _ b.property
    have hb := (hH.1.1 _ (hI b.property)).1
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ 8 * hat b)).mp
      (closure_ball_subset_closedBall _ _ hx)
    exact hx'.trans_lt (show 8 * hat b < K.rSep * b.val.radius by
      dsimp only [A₀, hat] at hsep₀ ⊢
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hsep₀ hb)
  let A : SamplingFamily d I (cube y h) 16 := {
    center := fun b => b.val.center
    radius := fun b => 8 * hat b
    generation := fun b => b.val.generation
    cutoff := ζ
    core := fun b => eBall b.val.center (6 * hat b)
    radius_pos := fun b => mul_pos (by norm_num) (hhat b)
    closure_subset := hball
    disjoint_same := by
      intro b b' hne hk
      apply Set.disjoint_left.mpr
      intro x hx hx'
      have hsepB := hH.2.1 _ (hI b.property) _ (hI b'.property)
        (fun he => hne (Subtype.ext he)) hk
      have hb := (hH.1.1 _ (hI b.property)).1
      have hb' := (hH.1.1 _ (hI b'.property)).1
      have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 8 * hat b)).mp hx
      have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hhat b'))).mp hx'
      have ht := vecEuclideanNorm_add_le (b.val.center - x) (x - b'.val.center)
      rw [show b.val.center - x + (x - b'.val.center) = b.val.center - b'.val.center by abel,
        vecEuclideanNorm_sub_comm b.val.center x] at ht
      have hp := mul_lt_mul_of_pos_right hsep₀ (add_pos hb hb')
      dsimp [A₀, hat] at *
      linarith only [h1, h2, ht, hsepB, hp]
    cutoff_nonneg := fun b x => ((faceRamp_bounds _ (hF b) _ (hhat b)).1 x).1
    cutoff_le_one := fun b x => ((faceRamp_bounds _ (hF b) _ (hhat b)).1 x).2
    support_subset := by
      intro b x hx
      have hx' : vecEuclideanNorm (x - b.val.center) < 7 * hat b := h7 b hx
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hhat b))).2
        (hx'.trans (by linarith only [hhat b]))
    compact_support := fun b => (isCompact_euclideanClosedBall b.val.center (R := 6.7 * hat b) (mul_nonneg (by norm_num) (hhat b).le)).of_isClosed_subset
      isClosed_closure (by rw [← closedEBall_eq _ (mul_nonneg (by norm_num) (hhat b).le)]; exact hζ b)
    core_measurable := fun b => (isOpen_lt (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)) continuous_const : IsOpen (eBall b.val.center (6 * hat b))).measurableSet
    core_subset := by
      intro b x hx
      have hx' : vecEuclideanNorm (x - b.val.center) < 6 * hat b := hx
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hhat b))).2
        (hx'.trans (by linarith only [hhat b]))
    cutoff_eq_one := fun b x hx => faceRamp_eq_one _ _
      (show vecEuclideanNorm (x - b.val.center) ≤ 6 * hat b from le_of_lt (show
        vecEuclideanNorm (x - b.val.center) < 6 * hat b from hx))
    cutoff_lipschitz := fun b => (faceRamp_bounds _ (hF b) _ (hhat b)).2
    cutoff_const := by
      intro b b' hlt
      refine ⟨ζ b b'.val.center, ?_⟩
      intro x hx
      have he : A₀ * b'.val.radius = 8 * hat b' := by dsimp [A₀, hat]; ring
      have hB : (b'.val.center, 8 * hat b') ∈ F b := by
        exact ⟨⟨b'.val, b'.val.center, A₀ * b'.val.radius⟩,
          ⟨b'.val, ⟨b'.property, hlt⟩, rfl⟩, Prod.ext rfl he⟩
      have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hhat b'))).mp hx
      apply faceRamp_constant_on_ball _ (hF b) _ (hhat b) hB x hx'.le b'.val.center
      change vecEuclideanNorm (b'.val.center - b'.val.center) ≤ 8 * hat b'
      rw [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
      exact mul_nonneg (by norm_num) (hhat b').le }
  exact ⟨A, ⟨instI⟩, fun b => ⟨rfl, rfl, rfl, rfl, h7 b⟩⟩

end IsotropicDrift.Foundations.FacesCore
