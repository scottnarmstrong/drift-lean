/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Measure.BallMaximalWeak

/-! # Superlevel sets of the centered maximal function with a variable cutoff -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

theorem isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

theorem volume_eBall_pos (x : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < volume (eBall x r) := by
  rw [eBall_eq_roundBall x hr]
  exact volume_euclideanBall_pos x hr

theorem volume_eBall_ne_top (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (eBall x r) ≠ ⊤ := by
  rw [eBall_eq_roundBall x hr]
  exact volume_euclideanBall_ne_top x hr.le

private theorem center_mem_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    x ∈ eBall x r := by
  rw [eBall_eq_roundBall x hr]
  exact center_mem_euclideanBall x hr

/-- Strict superlevels are open, as asserted in Section 8. A slightly enlarged
witness ball preserves the strict threshold for every sufficiently close center. -/
theorem isOpen_truncatedBallMaximal_gt (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8) (lam : ℝ≥0∞) :
    IsOpen {x | lam < truncatedBallMaximal f l x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change lam < truncatedBallMaximal f l x at hx
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hx
  obtain ⟨hlt, hmean⟩ := lt_iSup_iff.mp ht
  have ht : 0 < t := (l x).coe_nonneg.trans_lt hlt
  let mass := ∫⁻ y in eBall x t, ENNReal.ofReal (vecNormSq (f y))
  let V : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ d) * volume (euclideanBall (0 : Vec d) 1)
  have hV (z : Vec d) {s : ℝ} (hs : 0 < s) : volume (eBall z s) = V s := by
    rw [eBall_eq_roundBall z hs, volume_euclideanBall_eq_unit_mul_of_pos z hs]
  have hcont : Continuous (fun s => lam * V s) := by
    have hVcont : Continuous V :=
      (ENNReal.continuous_mul_const (volume_euclideanBall_ne_top (0 : Vec d) zero_le_one)).comp
        (ENNReal.continuous_ofReal.comp (continuous_id.pow d))
    exact (ENNReal.continuous_const_mul (ne_top_of_lt hmean)).comp hVcont
  have hmass : lam * V t < mass := by
    rw [← hV x ht]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (volume_eBall_pos x ht).ne')
      (Or.inl (volume_eBall_ne_top x ht))).mp (by simpa only [ballEnergy, div_eq_mul_inv, mul_comm] using hmean)
  obtain ⟨eps, heps, hnear⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) t hmass
  let s := t + eps / 2
  have hts : t < s := by dsimp [s]; linarith only [heps]
  have hs := ht.trans hts
  have hms : lam * V s < mass := hnear (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts.le)]
    dsimp [s]
    linarith only [heps])
  let delta := min (s - t) (8 * (s - (l x : ℝ)))
  have hdelta : 0 < delta := lt_min (sub_pos.mpr hts)
    (mul_pos (by norm_num) (sub_pos.mpr (hlt.trans hts)))
  filter_upwards [(isOpen_eBall x delta).mem_nhds (center_mem_eBall x hdelta)] with y hy
  change vecEuclideanNorm (y - x) < delta at hy
  have hxy : vecEuclideanNorm (x - y) < s - t := by
    rw [vecEuclideanNorm_sub_comm]
    exact hy.trans_le (min_le_left _ _)
  have hyl : (l y : ℝ) < s := by
    have h := (le_abs_self ((l y : ℝ) - l x)).trans (hl y x)
    have hy' := hy.trans_le (min_le_right (s - t) (8 * (s - (l x : ℝ))))
    linarith only [h, hy']
  have hincl : eBall x t ⊆ eBall y s := eBall_subset_of_norm_add_le (by linarith only [hxy])
  have hmean' : lam < ballEnergy f y s := by
    unfold ballEnergy
    rw [mul_comm, ← div_eq_mul_inv]
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (volume_eBall_pos y hs).ne')
      (Or.inl (volume_eBall_ne_top y hs))).mpr
    rw [hV y hs]
    exact hms.trans_le (lintegral_mono_set hincl)
  exact hmean'.trans_le (ballEnergy_le_truncatedBallMaximal f l hyl)

theorem measurable_truncatedBallMaximal (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8) :
    Measurable (truncatedBallMaximal f l) :=
  (lowerSemicontinuous_iff_isOpen_preimage.2
    (isOpen_truncatedBallMaximal_gt f l hl)).measurable

/-- The centered cutoff supremum is bounded by the uncentered maximal function. -/
theorem truncatedBallMaximal_le_uncentered (f : Vec d → Vec d) (l : Vec d → ℝ≥0) (x : Vec d) :
    truncatedBallMaximal f l x ≤ uncenteredBallMaximal (fun y => vecNormSq (f y)) x := by
  refine iSup_le fun t => iSup_le fun hlt => ?_
  have ht : 0 < t := (l x).coe_nonneg.trans_lt hlt
  simpa only [ballEnergy, eBall_eq_roundBall x ht, abs_of_nonneg (vecNormSq_nonneg _)] using
    (lintegralAverage_le_uncenteredBallMaximal (fun y => vecNormSq (f y))
      ht (center_mem_euclideanBall x ht))

/-- Weak (1,1) at Section 8. The uncentered weak bound gives the constant `3^d`. -/
theorem volume_truncatedBallMaximal_gt_le (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hf : Integrable (fun x => vecNormSq (f x)) volume) {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < truncatedBallMaximal f l x} ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / lam) *
        ∫⁻ x, ENNReal.ofReal (vecNormSq (f x)) := by
  have hsub : {x | ENNReal.ofReal lam < truncatedBallMaximal f l x} ⊆
      {x | ENNReal.ofReal lam < uncenteredBallMaximal (fun y => vecNormSq (f y)) x} :=
    fun x hx => lt_of_lt_of_le hx (truncatedBallMaximal_le_uncentered f l x)
  have h := volume_set_lt_uncenteredBallMaximal_le (fun x => vecNormSq (f x)) lam hlam hf
  simp only [abs_of_nonneg (vecNormSq_nonneg _)] at h
  have hc : 0 ≤ (3 : ℝ) ^ d / lam := div_nonneg (by positivity) hlam.le
  rw [ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hf
    (ae_of_all _ fun x => vecNormSq_nonneg (f x))] at h
  exact (measure_mono hsub).trans h

/-- The threshold `lambda_*` of Section 8. -/
@[expose] noncomputable def gradientLevel (d : ℕ) (sigma sigma' : ℝ) (lam₀ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (5 : ℝ) ^ d * (200 / (sigma' - sigma)) ^ d) * lam₀

/-- The strict superlevel in Section 8 contains no ball of the stated radius.
The field is extended by zero outside `2B`, as in the paper. -/
theorem not_subset_truncatedBallMaximal_gt (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hf : Integrable (fun x => vecNormSq (f x)) volume) {y : Vec d} {R : ℝ} (hR : 0 < R)
    (hfzero : f =ᵐ[volume.restrict (eBall y (2 * R))ᶜ] 0)
    {sigma sigma' : ℝ} (hs : sigma < sigma') (lam : ℝ≥0)
    (hlam : gradientLevel d sigma sigma' (ballEnergy f y (2 * R)) ≤ (lam : ℝ≥0∞))
    (z : Vec d) :
    ¬ eBall z ((sigma' - sigma) * R / 100) ⊆ {x | (lam : ℝ≥0∞) < truncatedBallMaximal f l x} := by
  let r := (sigma' - sigma) * R / 100
  let c := 200 / (sigma' - sigma)
  let g := fun x => ENNReal.ofReal (vecNormSq (f x))
  let mass := ∫⁻ x, g x
  have hr : 0 < r := div_pos (mul_pos (sub_pos.mpr hs) hR) (by norm_num)
  have hc : 0 < c := div_pos (by norm_num) (sub_pos.mpr hs)
  have hmass : mass = ∫⁻ x in eBall y (2 * R), g x := by
    have hz : (∫⁻ x in (eBall y (2 * R))ᶜ, g x) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hfzero] with x hx
      simp [g, hx, vecNormSq, vecDot]
    have hsplit := lintegral_add_compl (μ := volume) g (isOpen_eBall y (2 * R)).measurableSet
    rw [hz, add_zero] at hsplit
    exact hsplit.symm
  have hmTop : mass ≠ ⊤ := by
    rw [show mass = ENNReal.ofReal (∫ x, vecNormSq (f x)) from
      (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun x => vecNormSq_nonneg (f x))).symm]
    exact ENNReal.ofReal_ne_top
  intro hsub
  have hmZero : mass ≠ 0 := by
    intro hm
    have hz : truncatedBallMaximal f l z = 0 := by
      apply le_antisymm _ bot_le
      refine iSup_le fun t => iSup_le fun _ => ?_
      have hzero : (∫⁻ x in eBall z t, g x) = 0 :=
        le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq hm) bot_le
      change (volume (eBall z t))⁻¹ * (∫⁻ x in eBall z t, g x) ≤ 0
      rw [hzero, mul_zero]
    have h := hsub (center_mem_eBall z hr)
    change (lam : ℝ≥0∞) < truncatedBallMaximal f l z at h
    rw [hz] at h
    exact (not_lt_of_ge bot_le) h
  have hbig : 0 < 2 * R := by positivity
  have henergy : volume (eBall y (2 * R)) * ballEnergy f y (2 * R) = mass := by
    rw [ballEnergy, ← mul_assoc, ENNReal.mul_inv_cancel (volume_eBall_pos y hbig).ne'
      (volume_eBall_ne_top y hbig), one_mul, hmass]
  have hscale : volume (eBall y (2 * R)) = ENNReal.ofReal (c ^ d) * volume (eBall z r) := by
    have hcr : c * r = 2 * R := by
      dsimp [c, r]
      field_simp [sub_ne_zero.mpr hs.ne']
      ring
    rw [← hcr]
    exact volume_eBall_dilate z y hr hc
  have hlower : ENNReal.ofReal (2 * (5 : ℝ) ^ d) * mass ≤
      (lam : ℝ≥0∞) * volume (eBall z r) := by
    have h := mul_le_mul_left hlam (volume (eBall z r))
    unfold gradientLevel at h
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (5 : ℝ) ^ d)] at h
    calc
      _ = ENNReal.ofReal (2 * (5 : ℝ) ^ d) *
          ((ENNReal.ofReal (c ^ d) * volume (eBall z r)) * ballEnergy f y (2 * R)) := by
        rw [← hscale, henergy]
      _ = (ENNReal.ofReal (2 * (5 : ℝ) ^ d) * ENNReal.ofReal (c ^ d) *
          ballEnergy f y (2 * R)) * volume (eBall z r) := by ac_rfl
      _ ≤ _ := h
  have hlampos : 0 < (lam : ℝ) := by
    by_contra! hn
    have h0 : lam = 0 := NNReal.coe_eq_zero.mp (le_antisymm hn lam.coe_nonneg)
    rw [h0, ENNReal.coe_zero, zero_mul] at hlower
    exact (not_le_of_gt (ENNReal.mul_pos (by positivity) hmZero)) hlower
  have hw := volume_truncatedBallMaximal_gt_le f l hf hlampos
  rw [ENNReal.ofReal_coe_nnreal] at hw
  have hup := (measure_mono hsub).trans hw
  have hdec : (lam : ℝ≥0∞) * ENNReal.ofReal ((3 : ℝ) ^ d / (lam : ℝ)) =
      ENNReal.ofReal ((3 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hlampos.le]
    congr 1
    field_simp
  have hbad := hlower.trans (mul_le_mul_right hup (lam : ℝ≥0∞))
  rw [← mul_assoc, hdec] at hbad
  have hstrict : ENNReal.ofReal ((3 : ℝ) ^ d) < ENNReal.ofReal (2 * (5 : ℝ) ^ d) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hp : (3 : ℝ) ^ d ≤ 5 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith only [hp, pow_pos (by norm_num : (0 : ℝ) < 5) d]
  exact (not_le_of_gt (ENNReal.mul_lt_mul_left hmZero hmTop hstrict)) hbad

end IsotropicDrift.GoodLambda
