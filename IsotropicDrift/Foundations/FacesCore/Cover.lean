/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume

/-!
# The dimensional round-ball cover inside the tripled cube

The cover and the conversions between ball and cube averages in
Section 8.
-/

public section

open Filter MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

variable {d : ℕ}

private theorem scaled_centers_cover (y : Vec d) {h : ℝ} (hh : 0 < h)
    (s : Finset (Vec d)) (hs : ∀ z ∈ s, z ∈ Metric.closedBall 0 1)
    (hcover : Metric.closedBall (0 : Vec d) 1 ⊆ ⋃ z ∈ s, euclideanBall z (1 / 16)) :
    (cube y (2 * h) ⊆ ⋃ z ∈ s, euclideanBall (y + h • z) (h / 16)) ∧
      ∀ z ∈ s, euclideanBall (y + h • z) (h / 8) ⊆ cube y (3 * h) := by
  constructor
  · intro x hx
    have hr := PoincareForms.cube_eq_metric_ball y (show 0 < 2 * h by positivity)
    rw [hr, mul_div_cancel_left₀ h (by norm_num : (2 : ℝ) ≠ 0), Metric.mem_ball, dist_eq_norm] at hx
    let w := h⁻¹ • (x - y)
    have hw : w ∈ Metric.closedBall (0 : Vec d) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, show w = h⁻¹ • (x - y) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
      exact (div_le_iff₀ hh).2 (by simpa only [one_mul] using hx.le)
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (hcover hw)
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < h / 16)).mpr
    have he : x - (y + h • z) = h • (w - z) := by
      dsimp only [w]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    rw [he, vecEuclideanNorm_smul, abs_of_pos hh, show h / 16 = h * (1 / 16) by ring]
    exact mul_lt_mul_of_pos_left
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 16)).mp hwz) hh
  · intro z hz x hx
    rw [PoincareForms.cube_eq_metric_ball y (show 0 < 3 * h by positivity), Metric.mem_ball, dist_eq_norm]
    have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs z hz
    have htt := (norm_le_vecEuclideanNorm (x - (y + h • z))).trans_lt
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < h / 8)).mp hx)
    have hsm : ‖h • z‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hz' hh.le
    have he : x - y = (x - (y + h • z)) + h • z := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith only [htt, hsm, hh])

/-- Balls of radius `h/16` cover `2Q`, their doubles lie in `3Q`, and
the number of balls depends only on dimension. -/
theorem exists_faceCover (d : ℕ) : ∃ N : ℕ,
    ∀ (y : Vec d) (h : ℝ), 0 < h → ∃ s : Finset (Vec d), s.card ≤ N ∧
      (cube y (2 * h) ⊆ ⋃ z ∈ s, euclideanBall z (h / 16)) ∧
      (∀ z ∈ s, euclideanBall z (h / 8) ⊆ cube y (3 * h)) := by
  classical
  let T := Metric.closedBall (0 : Vec d) 1
  have hc : IsCompact T := ProperSpace.isCompact_closedBall _ _
  obtain ⟨s, hsT, hsf, hcov⟩ := hc.elim_finite_subcover_image
    (c := fun z : Vec d => euclideanBall z (1 / 16)) (fun z _ => isOpen_euclideanBall z _)
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, center_mem_euclideanBall z (by norm_num)⟩)
  let s₀ := hsf.toFinset
  have hcov' : T ⊆ ⋃ z ∈ s₀, euclideanBall z (1 / 16) := by
    simpa only [s₀, Set.Finite.mem_toFinset] using hcov
  refine ⟨s₀.card, ?_⟩
  intro y h hh
  let f (z : Vec d) := y + h • z
  obtain ⟨h₁, h₂⟩ := scaled_centers_cover y hh s₀
    (fun z hz => hsT (hsf.mem_toFinset.mp hz)) hcov'
  refine ⟨s₀.image f, Finset.card_image_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (h₁ hx)
    exact mem_iUnion₂.mpr ⟨f z, Finset.mem_image_of_mem _ hz, hzx⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact h₂ w hw

private theorem volume_ball_scale (y z : Vec d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    volume (euclideanBall z t) = ENNReal.ofReal ((t / s) ^ d) * volume (euclideanBall y s) := by
  rw [volume_euclideanBall_eq_unit_mul_of_pos z ht, volume_euclideanBall_eq_unit_mul_of_pos y hs,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ t hs.ne']

private theorem normalizedVolume_le_smul_of_subset {U V : Set (Vec d)} (hUV : U ⊆ V)
    {k : ℝ≥0∞} (hU₀ : volume U ≠ 0) (hU : volume U ≠ ∞) (hV : volume V ≠ ∞)
    (hvol : volume V = k * volume U) : normalizedVolumeOn U ≤ k • normalizedVolumeOn V := by
  rw [normalizedVolumeOn, normalizedVolumeOn, smul_smul]
  have hV₀ : volume V ≠ 0 := ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hU₀) (measure_mono hUV))
  have hmul : k * (volume V)⁻¹ = (volume U)⁻¹ := by
    have he : (volume U)⁻¹ * volume V = k := by
      rw [hvol, mul_left_comm, ENNReal.inv_mul_cancel hU₀ hU, mul_one]
    nth_rw 1 [← he]
    rw [mul_assoc, ENNReal.mul_inv_cancel hV₀ hV, mul_one]
  rw [hmul]
  exact _root_.smul_le_smul_left (volume U)⁻¹ (Measure.restrict_mono_set volume hUV)

/-- A double covering ball has a normalized measure dominated by a
dimensional multiple of the normalized measure on `3Q`. -/
theorem exists_doubleBall_normalizedVolume_le (d : ℕ) : ∃ k : ℝ≥0∞, k ≠ ∞ ∧
    ∀ (y z : Vec d) (h : ℝ), 0 < h → euclideanBall z (h / 8) ⊆ cube y (3 * h) →
    normalizedVolumeOn (euclideanBall z (h / 8)) ≤ k • normalizedVolumeOn (cube y (3 * h)) := by
  let v := volume (euclideanBall (0 : Vec d) (1 / 8))
  have hv0 : v ≠ 0 := (volume_euclideanBall_pos _ (by norm_num)).ne'
  have hvt : v ≠ ∞ := volume_euclideanBall_ne_top _ (by norm_num)
  let k := ENNReal.ofReal ((3 : ℝ) ^ d) * v⁻¹
  have hkt : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hv0)
  refine ⟨k, hkt, ?_⟩
  intro y z h hh hsub
  have hr : 0 < h / 8 := by positivity
  apply normalizedVolume_le_smul_of_subset hsub (volume_euclideanBall_pos z hr).ne'
    (volume_euclideanBall_ne_top z hr.le) (PoincareForms.volume_cube_lt_top y (by positivity)).ne
  rw [PoincareForms.volume_cube y (show 0 < 3 * h by positivity),
    volume_ball_scale (0 : Vec d) z (by norm_num : (0 : ℝ) < 1 / 8) hr,
    show h / 8 / (1 / 8) = h by ring, mul_pow, ENNReal.ofReal_mul (by positivity)]
  change _ = (ENNReal.ofReal ((3 : ℝ) ^ d) * v⁻¹) * (ENNReal.ofReal (h ^ d) * v)
  rw [show (ENNReal.ofReal ((3 : ℝ) ^ d) * v⁻¹) * (ENNReal.ofReal (h ^ d) * v) =
    (ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal (h ^ d)) * (v⁻¹ * v) by ac_rfl,
    ENNReal.inv_mul_cancel hv0 hvt, mul_one]

private theorem ball_volume_eq_const_mul_twoCube (y z : Vec d) {h : ℝ} (hh : 0 < h) :
    volume (euclideanBall z (h / 16)) =
      (volume (euclideanBall (0 : Vec d) (1 / 16)) * (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹) * volume (cube y (2 * h)) := by
  let v := volume (euclideanBall (0 : Vec d) (1 / 16))
  have hB : 0 < h / 16 := by positivity
  have htwo : ENNReal.ofReal ((2 : ℝ) ^ d) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rw [volume_ball_scale (0 : Vec d) z (by norm_num : (0 : ℝ) < 1 / 16) hB,
    show h / 16 / (1 / 16) = h by ring, PoincareForms.volume_cube y (show 0 < 2 * h by positivity),
    mul_pow, ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (h ^ d) * v = _
  rw [mul_assoc, ← mul_assoc ((ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹),
    ENNReal.inv_mul_cancel htwo ENNReal.ofReal_ne_top, one_mul, mul_comm v]

private theorem normalizedVolume_restrict_ball_le (y z : Vec d) {h : ℝ} (hh : 0 < h) :
    (normalizedVolumeOn (cube y (2 * h))).restrict (euclideanBall z (h / 16)) ≤
      (volume (euclideanBall (0 : Vec d) (1 / 16)) * (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹) •
        normalizedVolumeOn (euclideanBall z (h / 16)) := by
  let V := cube y (2 * h)
  let B := euclideanBall z (h / 16)
  let k := volume (euclideanBall (0 : Vec d) (1 / 16)) * (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹
  have hV₀ : volume V ≠ 0 := (PoincareForms.volume_cube_pos y (by positivity)).ne'
  have hVt : volume V ≠ ∞ := (PoincareForms.volume_cube_lt_top y (by positivity)).ne
  have hB₀ : volume B ≠ 0 := (volume_euclideanBall_pos z (by positivity)).ne'
  have hBt : volume B ≠ ∞ := volume_euclideanBall_ne_top z (by positivity)
  have he : k * (volume B)⁻¹ = (volume V)⁻¹ := by
    have h := ball_volume_eq_const_mul_twoCube y z hh
    change volume B = k * volume V at h
    have hk : k = volume B * (volume V)⁻¹ := by rw [h, mul_assoc, ENNReal.mul_inv_cancel hV₀ hVt, mul_one]
    nth_rw 1 [hk]
    rw [mul_right_comm, ENNReal.mul_inv_cancel hB₀ hBt, one_mul]
  change (normalizedVolumeOn V).restrict B ≤ k • normalizedVolumeOn B
  rw [normalizedVolumeOn, Measure.restrict_smul, volumeOn,
    Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet,
    normalizedVolumeOn, smul_smul, he]
  exact _root_.smul_le_smul_left (volume V)⁻¹ (Measure.restrict_mono_set volume inter_subset_left)

/-- Assemble the ball estimates with normalized volume on `2Q`. -/
theorem exists_faceCover_norm_bound (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (y : Vec d) (h : ℝ), 0 < h →
      ∀ (f : Vec d → ℝ) (D : ℝ≥0∞), (∀ x, 0 ≤ f x) →
      AEStronglyMeasurable f (normalizedVolumeOn (cube y (2 * h))) →
      (∀ z, euclideanBall z (h / 8) ⊆ cube y (3 * h) →
        eLpMeanNormOn (euclideanBall z (h / 16)) p f ≤ D) →
      eLpMeanNormOn (cube y (2 * h)) p f ≤ C * D := by
  obtain ⟨N, hN⟩ := exists_faceCover d
  let k := volume (euclideanBall (0 : Vec d) (1 / 16)) * (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹
  let K := k ^ (1 / p).toReal
  have hk : k ≠ ∞ := ENNReal.mul_ne_top (volume_euclideanBall_ne_top _ (by norm_num))
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hK : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hk
  refine ⟨(N : ℝ≥0∞) * K, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK, ?_⟩
  intro y h hh f D hf hfm hlocal
  obtain ⟨s, hs, hcover, hdouble⟩ := hN y h hh
  let μ := normalizedVolumeOn (cube y (2 * h))
  let g (z : Vec d) := (euclideanBall z (h / 16)).indicator f
  change eLpNorm f p μ ≤ _
  calc
    _ ≤ eLpNorm (∑ z ∈ s, g z) p μ := by
      apply eLpNorm_mono_ae_real hfm
      have hx := ae_restrict_mem (μ := volume) (PoincareForms.isOpen_cube y (2 * h)).measurableSet
      have hxμ : ∀ᵐ x ∂μ, x ∈ cube y (2 * h) := Measure.ae_smul_measure_le _ hx
      filter_upwards [hxμ] with x hx
      obtain ⟨z, hzs, hz⟩ := mem_iUnion₂.mp (hcover hx)
      rw [Real.norm_of_nonneg (hf x), Finset.sum_apply]
      have hn (w : Vec d) : 0 ≤ g w x := indicator_nonneg (fun _ _ => hf _) _
      exact (show f x = g z x from (indicator_of_mem hz f).symm).le.trans
        (Finset.single_le_sum (fun w _ => hn w) hzs)
    _ ≤ ∑ z ∈ s, eLpNorm (g z) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ _z ∈ s, K * D := by
      apply Finset.sum_le_sum
      intro z hz
      rw [show g z = (euclideanBall z (h / 16)).indicator f from rfl,
        eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_euclideanBall _ _).measurableSet]
      exact (eLpNorm_le_of_measure_le_smul (normalizedVolume_restrict_ball_le y z hh)).trans
        (mul_le_mul_right (hlocal z (hdouble z hz)) _)
    _ ≤ (N : ℝ≥0∞) * K * D := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_left (by exact_mod_cast hs) _

end IsotropicDrift.Foundations.FacesCore
