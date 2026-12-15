/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.Clearing.CountScale
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Foundations.GeomCount.CubeCover
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sparse generations in a retained double

The cube covering argument in `Proofs.Hierarchy.Coverage` with just the
single covered-fraction bound needed for current removal (Section 8).
Here the smallness hypothesis is on the dimensional radius-ratio bound
from `KitConstants.Standing`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem volume_fraction_of_cover (S : ScaleParameters K α) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (k : ℕ)
    (y : PDE.Vec d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s)
    (hr : ∀ β ∈ H, β.generation = k → 6 * cAttach d * (cRad d * β.radius) ≤ t)
    (Q : Finset (PDE.Vec d))
    (hQ : closedEBall y (2 * s) ⊆ ⋃ q ∈ Q, cube q (S.r k)) :
    coveredFraction H y s k ≤ ENNReal.ofReal
      ((Q.card : ℝ) * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) * (t / s) ^ d) := by
  obtain ⟨F, hF, hcard⟩ := finite_generation_in_cubes hH k Q
  have hsub : eBall y s ∩ (⋃ β ∈ {β ∈ H | β.generation = k},
      eBall β.center (6 * cAttach d * (cRad d * β.radius))) ⊆ ⋃ β ∈ F, eBall β.center t := by
    rintro w ⟨hwy, hw⟩
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hw
    have hwβ' : PDE.vecEuclideanNorm (w - β.center) < t := (show _ < _ from hwβ).trans_le
      (hr β hβ.1 hβ.2)
    have hdist : PDE.vecEuclideanNorm (β.center - y) < 2 * s := by
      rw [← sub_add_sub_cancel β.center w y]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans_lt
      rw [PDE.vecEuclideanNorm_sub_comm β.center w]
      have hy : PDE.vecEuclideanNorm (w - y) < s := hwy
      linarith only [hwβ', hy, hts]
    have hβF : β ∈ (↑F : Set (Label d)) := by
      rw [hF]
      exact ⟨hβ.1, hβ.2, hQ hdist.le⟩
    exact mem_iUnion₂.mpr ⟨β, hβF, hwβ'⟩
  have hv := (measure_mono (μ := volume) hsub).trans
    (measure_biUnion_finset_le (μ := volume) F (fun β => eBall β.center t))
  simp only [volume_eBall_scale y _ hs ht, Finset.sum_const, nsmul_eq_mul] at hv
  unfold coveredFraction
  calc
    _ ≤ ((F.card : ℝ≥0∞) * (ENNReal.ofReal ((t / s) ^ d) * volume (eBall y s))) /
        volume (eBall y s) := ENNReal.div_le_div_right hv _
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((t / s) ^ d) := by
      rw [← mul_assoc, ENNReal.mul_div_cancel_right (volume_eBall_pos y hs) (volume_eBall_ne_top y s)]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem covered_bound_of_count_power (S : ScaleParameters K α) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (k : ℕ) (hk : 9 ≤ k)
    (y : PDE.Vec d) {s : ℝ} (hs : 0 < s)
    (hnext : S.r k ^ (2.1 * K.tau α) * S.r (k - 8) ≤ 10 * cRad d * s)
    (hC : 0 < cAttach d)
    (hscale : (60 * 3 ^ (8 : ℝ) * cRad d * cAttach d) ≤ S.r (k - 9) ^ (0.35 * K.tau α))
    (hcount : ( (4 * (60 * 3 ^ (8 : ℝ) * cRad d * cAttach d)) ^ d * 10 ^ d) *
      (20 + (S.capN (k + 3) : ℝ)) ≤ S.r (k - 9) ^ (K.tau α / 100))
    (hd : 1 ≤ d) :
    coveredFraction H y s k ≤ ENNReal.ofReal (S.r (k - 9) ^ (-((d : ℝ) * K.tau α / 8))) := by
  let C : ℝ := 60 * 3 ^ (8 : ℝ) * cRad d * cAttach d
  let u := S.r (k - 9) ^ (-0.35 * K.tau α)
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  have hu : 0 < u := Real.rpow_pos_of_pos (hierarchy_radius_pos S _) _
  have hCpos : 0 < C := by dsimp [C, cRad]; positivity
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hcbase : 60 ≤ 60 * 3 ^ (8 : ℝ) * cRad d :=
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) hRad)
  have hC6 : 6 * cAttach d ≤ C :=
     mul_le_mul_of_nonneg_right ((by norm_num : (6 : ℝ) ≤ 60).trans hcbase) hC.le
  have hC30 : 30 * cAttach d ≤ 4 * C := by
    have h := mul_le_mul_of_nonneg_right ((by norm_num : (30 : ℝ) ≤ 60).trans hcbase) hC.le
    exact h.trans (le_mul_of_one_le_left hCpos.le (by norm_num))
  have hCu : C * u ≤ 1 := by
    dsimp [u]
    rw [show -0.35 * K.tau α = -(0.35 * K.tau α) by ring,
      Real.rpow_neg (hierarchy_radius_pos S _).le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos (hierarchy_radius_pos S _) _)).mpr hscale
  have hupper (β : Label d) (hβ : β ∈ H) (hg : β.generation = k) :
      cRad d * β.radius ≤ S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k := by
    have h := (hH.2.2.1 β hβ).2
    rwa [hg] at h
  have hdecay : S.r (k - 1) ^ (-(2.25 * K.tau α)) ≤ u := by
    apply (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _)
      (show -(2.25 * K.tau α) ≤ -0.35 * K.tau α by linarith only [hτ])).trans
    exact Real.rpow_le_rpow_of_nonpos (hierarchy_radius_pos S _)
      (hierarchy_radius_mono S (by omega)) (by linarith only [hτ])
  have hgeom :
      coveredFraction H y s k ≤ ENNReal.ofReal
        (((4 * C) ^ d * 10 ^ d) * (20 + (S.capN (k + 3) : ℝ)) * u ^ d) := by
    by_cases hrs : S.r k ≤ s
    · let t := (6 * cAttach d * u) * S.r k
      have ht : 0 < t := by dsimp [t]; exact mul_pos (by positivity) (hierarchy_radius_pos S _)
      have htu := (mul_le_mul_of_nonneg_right hC6 hu.le).trans hCu
      have hts : t ≤ s := (mul_le_of_le_one_left (hierarchy_radius_pos S _).le htu).trans hrs
      obtain ⟨Q, hQcard, hQ⟩ :=
        Foundations.cover_euclidean_ball_by_five_pow y (hierarchy_radius_pos S k) hrs
      refine (volume_fraction_of_cover S hH k y hs ht hts ?_ Q hQ).trans ?_
      · intro β hβ hg
        exact (mul_le_mul_of_nonneg_left (hupper β hβ hg) (by positivity)).trans
          (by
            dsimp [t]
            rw [mul_assoc (6 * cAttach d) u (S.r k)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdecay (hierarchy_radius_pos S _).le) (by positivity))
      · apply ENNReal.ofReal_le_ofReal
        have hh : (5 * s / S.r k) * (t / s) = (30 * cAttach d) * u := by
          dsimp [t]
          field_simp [(hierarchy_radius_pos S k).ne', hs.ne']
          ring
        calc
          _ ≤ (5 * s / S.r k) ^ d * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) *
              (t / s) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQcard (by positivity))
              (by positivity)
          _ = ((30 * cAttach d) ^ d * 10 ^ d) * (20 + (S.capN (k + 3) : ℝ)) * u ^ d := by
              calc
              _ = ((5 * s / S.r k) * (t / s)) ^ d *
                  (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) := by rw [mul_pow]; ring
              _ = _ := by rw [hh, mul_pow]; ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC30 d)
                (by positivity)) (by positivity)) (by positivity)
    · have hwin := hierarchy_next_window S k hk
      let t := C * u * s
      have ht : 0 < t := by dsimp [t]; positivity
      have hts : t ≤ s := mul_le_of_le_one_left hs.le hCu
      obtain ⟨Q, hQcard, hQ⟩ := Foundations.cover_euclidean_ball_by_four_pow y
        (hierarchy_radius_pos S k) (show 0 ≤ 2 * s by positivity)
        (by linarith only [lt_of_not_ge hrs])
      refine (volume_fraction_of_cover S hH k y hs ht hts ?_ Q hQ).trans ?_
      · intro β hβ hg
        have h := (hupper β hβ hg).trans (hwin.trans
          (mul_le_mul_of_nonneg_left hnext (by positivity)))
        calc
          _ ≤ (6 * cAttach d) * ((3 : ℝ) ^ (8 : ℝ) * u * (10 * cRad d * s)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = t := by dsimp [t, C]; ring
      · apply ENNReal.ofReal_le_ofReal
        have hQcard' : (Q.card : ℝ) ≤ 4 ^ d := by exact_mod_cast hQcard
        rw [show t / s = C * u by dsimp [t]; exact mul_div_cancel_right₀ _ hs.ne']
        calc
          _ ≤ 4 ^ d * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) * (C * u) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQcard' (by positivity))
              (by positivity)
          _ = _ := by rw [mul_pow (4 : ℝ), mul_pow C]; ring
  refine hgeom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu' : u ^ d = S.r (k - 9) ^ ((-0.35 * K.tau α) * (d : ℝ)) := by
    rw [Real.rpow_mul (hierarchy_radius_pos S _).le, Real.rpow_natCast]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : K.tau α / 100 + (-0.35 * K.tau α) * (d : ℝ) ≤
      -((d : ℝ) * K.tau α / 8) := by
    nlinarith only [hτ, mul_nonneg hτ.le (sub_nonneg.mpr hd')]
  calc
    _ ≤ S.r (k - 9) ^ (K.tau α / 100) * u ^ d :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := by
      rw [hu', ← Real.rpow_add (hierarchy_radius_pos S _)]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) hcoef

/-- The covered-fraction estimate at an observation radius large enough to
see the next generation (Section 7 and Section 8). -/
theorem exists_clearing_covered_fraction (hd : 3 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α),
      gHole S ≤ ε → ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (y : PDE.Vec d) (s : ℝ), 0 < s → ∀ k : ℕ, 9 ≤ k →
      S.r k ^ (2.1 * K.tau α) * S.r (k - 8) ≤ 10 * cRad d * s →
      coveredFraction H y s k ≤ ENNReal.ofReal (S.r (k - 9) ^ (-((d : ℝ) * K.tau α / 8))) := by
  let C := 60 * 3 ^ (8 : ℝ) * cRad d * cAttach d
  have hc : 0 < cAttach d := zero_lt_one.trans_le (one_le_cAttach d)
  have hC : 0 < C := by dsimp [C]; positivity [cRad_pos d]
  obtain ⟨ε, hε, hCount⟩ := exists_clearing_count_power d ((4 * C) ^ d * 10 ^ d) (by positivity)
  let L := Real.logb 3 C / 0.35
  let μ := 2 * cRad d * cAttach d * (3 : ℝ) ^ (-L)
  have hμ : 0 < μ := mul_pos (by positivity [cRad_pos d]) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨min ε μ, lt_min hε hμ, ?_⟩
  intro K α S hg n H hH y s hs k hk hnext
  have hCount' := hCount K α S (hg.trans (min_le_left _ _)) k hk
  have hbase := tau_mul_base_ge_of_gHole_le S L (hg.trans (min_le_right _ _))
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hm : (S.mBase : ℝ) ≤ (S.m (k - 9) : ℝ) := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent hτ S.one_le_mBase _)
  have hL := hbase.trans (mul_le_mul_of_nonneg_left hm hτ.le)
  have hScale : C ≤ S.r (k - 9) ^ (0.35 * K.tau α) := by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    apply (Real.logb_le_iff_le_rpow (by norm_num) hC).mp
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.35)).mp hL
    linarith only [h]
  exact covered_bound_of_count_power S hH k hk y hs hnext hc hScale hCount' (by omega)

end IsotropicDrift.Construction
