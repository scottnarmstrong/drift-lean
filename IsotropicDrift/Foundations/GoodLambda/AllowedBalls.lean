/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Measure.BallMaximal
public import PDEFoundation.Analysis.HilbertDictionary
import PDEFoundation.Geometry.EuclideanBall.Interior

/-! # Allowed balls for the gradient maximal function -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The `Frozen` open ball agrees with the native round ball at positive radii. -/
theorem eBall_eq_roundBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall x r = euclideanBall x r := by
  ext y
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

/-- The mean of the squared Euclidean magnitude, as in Section 8. -/
@[expose] noncomputable def ballEnergy (f : Vec d → Vec d) (x : Vec d) (t : ℝ) : ℝ≥0∞ :=
  (volume (eBall x t))⁻¹ * ∫⁻ y in eBall x t, ENNReal.ofReal (vecNormSq (f y))

/-- The centered maximal function with the strict cutoff in Section 8. -/
@[expose] noncomputable def truncatedBallMaximal
    (f : Vec d → Vec d) (l : Vec d → ℝ≥0) (x : Vec d) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : (l x : ℝ) < t), ballEnergy f x t

theorem ballEnergy_le_truncatedBallMaximal (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    {x : Vec d} {t : ℝ} (ht : (l x : ℝ) < t) :
    ballEnergy f x t ≤ truncatedBallMaximal f l x :=
  le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem norm_sub_triangle (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  convert vecEuclideanNorm_add_le (x - y) (y - z) using 2
  abel

theorem eBall_subset_of_norm_add_le {x z : Vec d} {r s : ℝ}
    (h : vecEuclideanNorm (x - z) + r ≤ s) : eBall x r ⊆ eBall z s := by
  intro y hy
  change vecEuclideanNorm (y - x) < r at hy
  change vecEuclideanNorm (y - z) < s
  exact (norm_sub_triangle y x z).trans_lt (by linarith only [hy, h])

theorem volume_eBall_dilate (x z : Vec d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    volume (eBall z (c * r)) = ENNReal.ofReal (c ^ d) * volume (eBall x r) := by
  have hcr := mul_pos hc hr
  rw [eBall_eq_roundBall z hcr, eBall_eq_roundBall x hr,
    volume_euclideanBall_eq_unit_mul_of_pos z hcr,
    volume_euclideanBall_eq_unit_mul_of_pos x hr, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hc.le d), mul_assoc]

private theorem ballEnergy_le_of_subset (f : Vec d → Vec d) {x z : Vec d}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hsub : eBall x r ⊆ eBall z (c * r)) :
    ballEnergy f x r ≤ ENNReal.ofReal (c ^ d) * ballEnergy f z (c * r) := by
  have hC : ENNReal.ofReal (c ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
  have hV : volume (eBall x r) ≠ 0 := by
    rw [eBall_eq_roundBall x hr]
    exact (volume_euclideanBall_pos x hr).ne'
  unfold ballEnergy
  rw [volume_eBall_dilate x z hr hc, ← mul_assoc,
    ENNReal.mul_inv (Or.inl hC) (Or.inr hV)]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hC ENNReal.ofReal_ne_top, one_mul]
  exact mul_le_mul_right (lintegral_mono_set hsub) _

private theorem cutoff_le_add {l : Vec d → ℝ≥0}
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8) (x y : Vec d) :
    (l x : ℝ) ≤ l y + vecEuclideanNorm (x - y) / 8 := by
  linarith only [(le_abs_self ((l x : ℝ) - l y)).trans (hl x y)]

/-- Allowed-radius comparisons (a), (b), (c) in Section 8.
The radius bound for the individual obstacles is in `obstacle_radius_lt`. -/
theorem allowed_ball_comparisons (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8)
    {z z' : Vec d} {r : ℝ} {lam A₀ : ℝ≥0∞}
    (hr : 0 < r) (hzz' : vecEuclideanNorm (z - z') = r / 5)
    (hA₀ : ENNReal.ofReal ((3 : ℝ) ^ d) < A₀)
    (hz : A₀ * lam < truncatedBallMaximal f l z)
    (hz' : truncatedBallMaximal f l z' ≤ lam) :
    (l z : ℝ) < r ∧
    ballEnergy f z (16 * r) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * lam ∧
    ∀ x ∈ eBall z r, ∀ t : ℝ, (l x : ℝ) < t → r ≤ t →
      ballEnergy f x t ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * lam := by
  have hdist (x : Vec d) (hx : x ∈ eBall z r) : vecEuclideanNorm (x - z') < 6 * r / 5 := by
    change vecEuclideanNorm (x - z) < r at hx
    exact (norm_sub_triangle x z z').trans_lt (by linarith only [hx, hzz'])
  have hcompare (x : Vec d) (hx : x ∈ eBall z r) (t : ℝ)
      (hlt : (l x : ℝ) < t) (hrt : r ≤ t) :
      ballEnergy f x t ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * lam := by
    have ht := hr.trans_le hrt
    have hd := hdist x hx
    have hz't : (l z' : ℝ) < 3 * t := by
      have h := cutoff_le_add hl z' x
      rw [vecEuclideanNorm_sub_comm z' x] at h
      linarith only [h, hd, hlt, hrt, hr]
    have hsub : eBall x t ⊆ eBall z' (3 * t) :=
      eBall_subset_of_norm_add_le (by linarith only [hd, hr, hrt])
    exact (ballEnergy_le_of_subset f ht (by norm_num) hsub).trans
      (mul_le_mul_right ((ballEnergy_le_truncatedBallMaximal f l hz't).trans hz') _)
  have hlz : (l z : ℝ) < r := by
    by_contra! hzr
    have hzz : z ∈ eBall z r := by
      rw [eBall_eq_roundBall z hr]
      exact center_mem_euclideanBall z hr
    have hN : truncatedBallMaximal f l z ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * lam :=
      iSup_le fun t => iSup_le fun ht => hcompare z hzz t ht (hzr.trans ht.le)
    exact (not_lt_of_ge (hN.trans (mul_le_mul_left hA₀.le lam))) hz
  refine ⟨hlz, ?_, hcompare⟩
  have hz'r : (l z' : ℝ) < 2 * (16 * r) := by
    have h := cutoff_le_add hl z' z
    rw [vecEuclideanNorm_sub_comm z' z, hzz'] at h
    linarith only [h, hlz, hr]
  have hsub : eBall z (16 * r) ⊆ eBall z' (2 * (16 * r)) :=
    eBall_subset_of_norm_add_le (by linarith only [hzz', hr])
  exact (ballEnergy_le_of_subset f (by positivity) (by norm_num) hsub).trans
    (mul_le_mul_right ((ballEnergy_le_truncatedBallMaximal f l hz'r).trans hz') _)

/-- Euclidean distance from a point to a set of native vectors. -/
@[expose] noncomputable def roundInfDist (z : Vec d) (U : Set (Vec d)) : ℝ :=
  Metric.infDist (Internal.toHilbert z) (Internal.toHilbert '' U)

theorem dist_toHilbert_eq (x z : Vec d) :
    dist (Internal.toHilbert x) (Internal.toHilbert z) = vecEuclideanNorm (x - z) := by
  rw [dist_eq_norm, ← map_sub, Internal.toHilbert_apply, Vec.vecEuclideanNorm_eq_norm_toHilbertVec]

/-- The obstacle cutoff of Section 8, including the empty family. -/
@[expose] noncomputable def obstacleCutoff {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) (z : Vec d) : ℝ≥0 :=
  I.sup (fun i => Real.toNNReal (((1 / 50 : ℝ) * a i - roundInfDist z (eBall (c i) (a i))) / 8))

/-- The obstacle-radius consequence of (a) in Section 8. -/
theorem obstacle_radius_lt {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) {z : Vec d} {r : ℝ}
    (hlz : (obstacleCutoff I c a z : ℝ) < r) {i : ι} (hi : i ∈ I)
    (hmeets : (eBall (c i) (a i) ∩ eBall z (16 * r)).Nonempty) :
    (1 / 50 : ℝ) * a i < 24 * r := by
  obtain ⟨y, hyD, hyB⟩ := hmeets
  have hd : roundInfDist z (eBall (c i) (a i)) ≤ vecEuclideanNorm (y - z) := by
    rw [vecEuclideanNorm_sub_comm y z, ← dist_toHilbert_eq]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hyD)
  change vecEuclideanNorm (y - z) < 16 * r at hyB
  have hl : (((1 / 50 : ℝ) * a i - roundInfDist z (eBall (c i) (a i))) / 8) ≤
      (obstacleCutoff I c a z : ℝ) := by
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_mono (Finset.le_sup (f := fun j => Real.toNNReal
      (((1 / 50 : ℝ) * a j - roundInfDist z (eBall (c j) (a j))) / 8)) hi))
  linarith only [hd, hyB, hl, hlz]

end IsotropicDrift.GoodLambda
