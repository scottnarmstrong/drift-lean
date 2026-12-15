/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.DirichletCore.Sampling
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation

/-!
# Admissibility of the sampling families

The paper, Section 11 and
Section 7.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem sampling_rescaled {p : ConstructionParams d} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) (hIH : I ⊆ H) (hA : 1 ≤ 3 / 4 * cRad d) :
    IsRescaledList H (3 / 4 * cRad d)
      ((fun β : Label d => (⟨β, β.center, (sampLabel β).radius⟩ : LBall d)) '' I) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
    change β = γ at he
    rw [he]
  · rintro _ ⟨β, hβ, rfl⟩
    have hβ0 := (hH.1.1 β (hIH hβ)).1.le
    change β ∈ H ∧ β.radius ≤ 3 / 4 * (cRad d * β.radius) ∧
      3 / 4 * (cRad d * β.radius) ≤ 3 / 4 * cRad d * β.radius ∧
      vecEuclideanNorm (β.center - β.center) ≤ 3 / 4 * cRad d * β.radius
    rw [← mul_assoc, sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact ⟨hIH hβ, le_mul_of_one_le_left hβ0 hA, le_rfl, mul_nonneg (zero_le_one.trans hA) hβ0⟩

private theorem sampling_radius_pos {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) {β : Label d} (hβ : β ∈ H) :
    0 < (sampLabel β).radius :=
  mul_pos (by norm_num) (expanded_radius_pos hH hβ)

private theorem sampLabel_closed_ball_subset {d : ℕ} {x : Vec d} {H : Set (Label d)}
    {β : Label d} (hr : 0 < cRad d * β.radius)
    (hβ : β ∈ labelsInside H 10 (connectedComponentIn (fillBalls H 10) x)) :
    closure (eBall (sampLabel β).center (sampLabel β).radius) ⊆
      connectedComponentIn (fillBalls H 10) x := by
  have hclosed : IsClosed (closedEBall (sampLabel β).center (sampLabel β).radius) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  apply (closure_minimal (fun y hy => (show vecEuclideanNorm (y - (sampLabel β).center) <
    (sampLabel β).radius from hy).le) hclosed).trans
  intro y hy
  apply hβ.2
  change vecEuclideanNorm (y - β.center) ≤ 3 / 4 * (cRad d * β.radius) at hy
  exact hy.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hr)

private theorem sampling_far {H : Set (Label d)} {β : Label d} (hr : 0 < (sampLabel β).radius)
    (hgap : ∀ γ ∈ H, γ.generation < β.generation →
      (sampLabel γ).radius ≤ (sampLabel β).radius / 16000)
    (hpaid : let L := (fun γ : Label d => (⟨γ, γ.center, (sampLabel γ).radius⟩ : LBall d)) ''
        {γ ∈ H | γ.generation < β.generation}
      ∀ (x : Vec d) (P : List (Vec d)), IsPolygonPath x β.center P →
        1000 * meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (vecEuclideanNorm (x - β.center)) →
        0.99 * vecEuclideanNorm (x - β.center) ≤ paidLength (ballsOfList L) P) :
    ∀ x, (17 / 25 : ℝ) * (sampLabel β).radius < vecEuclideanNorm (x - (sampLabel β).center) →
      (2 / 3 : ℝ) * (sampLabel β).radius ≤ quotientDistBalls
        {q | ∃ s' ∈ sampLabel '' H, s'.generation < (sampLabel β).generation ∧
          q = (s'.center, s'.radius)} x (sampLabel β).center := by
  let L := (fun γ : Label d => (⟨γ, γ.center, (sampLabel γ).radius⟩ : LBall d)) ''
    {γ ∈ H | γ.generation < β.generation}
  have hL : ballsOfList L = {q | ∃ s' ∈ sampLabel '' H, s'.generation < (sampLabel β).generation ∧
      q = (s'.center, s'.radius)} := by
    ext q
    constructor
    · rintro ⟨_, ⟨γ, ⟨hγ, hj⟩, rfl⟩, rfl⟩
      exact ⟨sampLabel γ, mem_image_of_mem _ hγ, hj, rfl⟩
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, hj, rfl⟩
      exact ⟨_, ⟨γ, ⟨hγ, hj⟩, rfl⟩, rfl⟩
  have hmeet : meetingRadius (ballsOfList L) (univ : Set (Vec d)) ≤
      ENNReal.ofReal ((sampLabel β).radius / 16000) := by
    rw [hL]
    exact iSup_le fun _ => iSup_le (by
      rintro ⟨_, ⟨γ, hγ, rfl⟩, hj, rfl⟩
      exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (hgap γ hγ hj))
  intro x hx
  change (17 / 25 : ℝ) * (sampLabel β).radius < vecEuclideanNorm (x - β.center) at hx
  rw [← hL]
  apply le_quotientDistBalls
  intro P hP
  change IsPolygonPath x β.center P at hP
  apply (show (2 / 3 : ℝ) * (sampLabel β).radius ≤
    0.99 * vecEuclideanNorm (x - β.center) by linarith only [hx, hr]).trans
  apply hpaid x P hP
  refine (mul_le_mul_of_nonneg_left hmeet (show (0 : ℝ≥0∞) ≤ 1000 from bot_le)).trans ?_
  rw [show (1000 : ℝ≥0∞) = ENNReal.ofReal 1000 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hx, hr])

/-- For a large enough base exponent, every interior component has the sampling
family required by `l.flattening(ii)` for the fixed cutoffs of Section 11.
The threshold is uniform in the stage, hierarchy and comparison domain. -/
theorem exists_flatHyp_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α →
      m₀ ≤ p.S.mBase → ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        ∀ (U : Set (Vec d)), Bornology.IsBounded U →
          ∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
            let C := connectedComponentIn (fillBalls H 10) x
            FlatHyp C (sampLabel '' labelsInside H 10 C) (sampCutoff H) := by
  have hr : 2 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hAttach : 2 ≤ cAttach d := hr.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  let A := 3 / 4 * cRad d
  let Amax := 2 * cRad d * cAttach d
  have hAm : 0 ≤ Amax := by dsimp [Amax]; positivity
  have h1 : 1 ≤ A := by dsimp [A]; linarith only [hr]
  have hAA : A ≤ Amax := by
    dsimp [A, Amax]
    linarith only [mul_le_mul_of_nonneg_left hAttach (show 0 ≤ 2 * cRad d by positivity), hr]
  have hAmSep : Amax ≤ K.rSep := (le_add_of_nonneg_left (mul_nonneg (by norm_num) hAm)).trans hSep
  have h2A : 2 * A ≤ K.rSep := by linarith only [hAA, hAm, hSep]
  obtain ⟨ms, hms⟩ := hierarchy_separation_threshold hd hAmSep (α := α)
  obtain ⟨mq, hmq⟩ := quotient_paid_threshold hd hα hSep
  obtain ⟨mg, hmg⟩ := hierarchy_scale_threshold (K := K) hα (Amax * 16000)
    (by dsimp [Amax]; positivity) (K.tau α / 4) (by have := hierarchy_tau_pos (K := K) hα; positivity)
  refine ⟨max ms (max mq mg), ?_⟩
  rintro ⟨K', E, α', S, η, Lam⟩ hK hAlpha
  dsimp only at hK hAlpha
  subst K' α'
  intro hm n H hH U hU x hx hclosure C
  let L (I : Set (Label d)) := (fun β : Label d =>
    (⟨β, β.center, (sampLabel β).radius⟩ : LBall d)) '' I
  have hL (I : Set (Label d)) (hI : I ⊆ H) : IsRescaledList H A (L I) :=
    sampling_rescaled hH hI h1
  have hsep := hms S ((le_max_left _ _).trans hm) n H hH A h1 hAA (L H) (hL H Subset.rfl)
  have hgsmall : gHole S ≤ 1 / 16000 := by
    have h := hmg S ((le_max_right _ _).trans ((le_max_right _ _).trans hm)) 0
    unfold gHole gammaStar
    rw [show -(K.tau α) / 4 = -(K.tau α / 4) by ring,
      Real.rpow_neg (hierarchy_radius_pos S _).le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (hierarchy_radius_pos S 0) _)).2
    linarith only [h]
  have hlocal : (labelsInside H 10 C).Finite := by
    apply (finite_labels_meeting_ten hH hU).subset
    intro β hβ
    have hc : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)
    exact ⟨hβ.1, β.center, hc, hclosure (subset_closure (hβ.2 hc))⟩
  have hCo : IsOpen C :=
    (isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _).connectedComponentIn
  refine ⟨hCo, hlocal.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨sampling_radius_pos hH hβ.1, sampLabel_closed_ball_subset (expanded_radius_pos hH hβ.1) hβ⟩
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ hne hj
    have hne' : β ≠ γ := fun he => hne (congrArg sampLabel he)
    have h := hsep.2 _ (mem_image_of_mem _ hβ.1) _ (mem_image_of_mem _ hγ.1) hne' hj
    change (K.rSep / A - 1) * ((sampLabel β).radius + (sampLabel γ).radius) ≤
      vecEuclideanNorm (β.center - γ.center) at h
    refine disjoint_left.mpr fun y hyβ hyγ => ?_
    have hcoef : 1 ≤ K.rSep / A - 1 := by
      have := (le_div_iff₀ (zero_lt_one.trans_le h1)).2 h2A
      linarith only [this]
    have hsum := add_pos (sampling_radius_pos hH hβ.1) (sampling_radius_pos hH hγ.1)
    have hle := (le_mul_of_one_le_left hsum.le hcoef).trans h
    have htri := vecEuclideanNorm_add_le (β.center - y) (y - γ.center)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center y] at htri
    exact (not_lt_of_ge hle) (htri.trans_lt (add_lt_add hyβ hyγ))
  · rintro _ ⟨β, hβ, rfl⟩
    have hβr := sampling_radius_pos hH hβ.1
    have hg : ∀ γ ∈ H, γ.generation < β.generation →
        (sampLabel γ).radius ≤ (sampLabel β).radius / 16000 := by
      intro γ hγ hj
      have h := hsep.1 _ (mem_image_of_mem _ hγ) _ (mem_image_of_mem _ hβ.1) hj
      exact h.trans ((mul_le_mul_of_nonneg_right hgsmall hβr.le).trans_eq (by ring))
    let I := {γ ∈ H | γ.generation < β.generation}
    have hpaid (y : Vec d) (P : List (Vec d)) (hP : IsPolygonPath y β.center P)
        (hlarge : 1000 * meetingRadius (ballsOfList (L I)) univ ≤
          ENNReal.ofReal (vecEuclideanNorm (y - β.center))) :
        0.99 * vecEuclideanNorm (y - β.center) ≤ paidLength (ballsOfList (L I)) P :=
      (hmq S ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) n H hH A h1 hAA (L I)
        (hL I fun _ h => h.1) univ y β.center P hP (fun _ _ => mem_univ _)).2 hlarge
    obtain ⟨hval, hLip, hSupp, hts, hgrad, hconst⟩ :=
      sampCutoff_bounds H (sampLabel β) hβr (sampling_far hβr hg hpaid)
    refine ⟨hval, hLip, hSupp, hts, hgrad, fun γ hγ => hconst γ ?_⟩
    exact image_mono (fun _ h => h.1) hγ

end IsotropicDrift.Foundations.DirichletCore
