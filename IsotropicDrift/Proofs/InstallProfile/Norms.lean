/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Normalized norms on Euclidean balls

Comparisons of the volume-normalized norms used by the local current bounds
(Section 13): a pointwise comparison, the passage to a smaller
ball, and a lower bound for the volume of a Euclidean ball.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The volume of a Euclidean ball scales with the `d`-th power of its radius. -/
theorem installProfile_volume_eBall (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (eBall z r) = ENNReal.ofReal (r ^ d) * volume (euclideanBall (0 : Vec d) 1) := by
  rw [Foundations.HarnackCore.eBall_eq_euclideanBall z hr,
    volume_euclideanBall_eq_unit_mul_of_pos z hr]

theorem installProfile_volume_eBall_pos (z : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < volume (eBall z r) := by
  rw [Foundations.HarnackCore.eBall_eq_euclideanBall z hr]
  exact volume_euclideanBall_pos z hr

theorem installProfile_volume_eBall_ne_top (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (eBall z r) ≠ ⊤ := by
  rw [Foundations.HarnackCore.eBall_eq_euclideanBall z hr]
  exact volume_euclideanBall_ne_top z hr.le

/-- Two concentric Euclidean balls whose radii differ by the factor `k`. -/
theorem installProfile_volume_eBall_mul (z : Vec d) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    volume (eBall z (k * r)) = ENNReal.ofReal (k ^ d) * volume (eBall z r) := by
  rw [installProfile_volume_eBall z (mul_pos hk hr), installProfile_volume_eBall z hr, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hk.le d), mul_assoc]

/-- A Euclidean ball contains the cube of side `2 r / √d`. -/
theorem installProfile_volume_eBall_lower (hd : 0 < d) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2 * r / Real.sqrt d) ^ d) ≤ volume (eBall z r) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hρ : 0 < r / Real.sqrt d := div_pos hr hs
  have hsub : Metric.ball z (r / Real.sqrt d) ⊆ eBall z r := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    change vecEuclideanNorm (x - z) < r
    refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - z)).trans_lt ?_
    have h := mul_lt_mul_of_pos_left hx hs
    rwa [mul_div_cancel₀ r hs.ne'] at h
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_pi_ball z hρ, Fintype.card_fin]
  congr 2
  ring

/-- The factor `|B|^{-1/(2d)}` of the normalized `L^{2d}` norm on a ball of radius `r`. -/
theorem installProfile_inv_volume_rpow_le (hd : 0 < d) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (volume (eBall z r))⁻¹ ^ (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt d / (2 * r))) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hρ : 0 < 2 * r / Real.sqrt d := div_pos (mul_pos two_pos hr) hs
  have hexp : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = 1 / (2 * (d : ℝ)) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast
    ring
  rw [hexp]
  have h := ENNReal.inv_le_inv.mpr (installProfile_volume_eBall_lower hd z hr)
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (pow_pos hρ d),
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hρ d))]
  congr 1
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : ((2 * r / Real.sqrt d) ^ d)⁻¹ = (Real.sqrt d / (2 * r)) ^ d := by
    rw [← inv_pow, inv_div]
  rw [he, Real.sqrt_eq_rpow (Real.sqrt d / (2 * r)), ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos hs (mul_pos two_pos hr)).le]
  congr 1
  field_simp

/-- A pointwise comparison `|f| ≤ c |g| + |h|` passes to the normalized norms. -/
theorem installProfile_avgLpNorm_le_add {U : Set (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g h : Vec d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (hg : AEStronglyMeasurable g (volume.restrict U))
    (hh : AEStronglyMeasurable h (volume.restrict U))
    (hb : ∀ᵐ x ∂volume.restrict U, |f x| ≤ c * |g x| + |h x|) :
    avgLpNorm p U f ≤ ENNReal.ofReal c * avgLpNorm p U g + avgLpNorm p U h := by
  unfold avgLpNorm
  have hf' : AEStronglyMeasurable f ((volume U)⁻¹ • volume.restrict U) := hf.smul_measure _
  have hg' : AEStronglyMeasurable g ((volume U)⁻¹ • volume.restrict U) := hg.smul_measure _
  have hh' : AEStronglyMeasurable h ((volume U)⁻¹ • volume.restrict U) := hh.smul_measure _
  have hga : AEStronglyMeasurable (fun x => c * |g x|) ((volume U)⁻¹ • volume.restrict U) :=
    hg'.norm.const_mul c
  have hha : AEStronglyMeasurable (fun x => |h x|) ((volume U)⁻¹ • volume.restrict U) := hh'.norm
  have h₁ : eLpNorm f p ((volume U)⁻¹ • volume.restrict U) ≤
      eLpNorm ((fun x => c * |g x|) + fun x => |h x|) p ((volume U)⁻¹ • volume.restrict U) := by
    refine eLpNorm_mono_ae_real hf' (Measure.ae_smul_measure ?_ _)
    filter_upwards [hb] with x hx
    rwa [Real.norm_eq_abs]
  refine h₁.trans ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · have e : (fun x => c * |g x|) = c • fun x => |g x| := rfl
    rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
    exact mul_le_mul_right (le_of_eq (eLpNorm_congr_norm_ae hg'.norm hg'
      (Filter.Eventually.of_forall fun x => by simp))) _
  · exact le_of_eq (eLpNorm_congr_norm_ae hha hh' (Filter.Eventually.of_forall fun x => by simp))

/-- Passage to a subset whose volume is at least a fixed fraction. -/
theorem installProfile_avgLpNorm_subset {U V : Set (Vec d)} {p : ℝ≥0∞}
    (hVU : V ⊆ U) (hV0 : volume V ≠ 0) (hVt : volume V ≠ ⊤) (hUt : volume U ≠ ⊤) {k : ℝ}
    (hk : 0 < k) (hvol : volume U ≤ ENNReal.ofReal k * volume V) (f : Vec d → ℝ) :
    avgLpNorm p V f ≤ ENNReal.ofReal (k ^ (1 / p).toReal) * avgLpNorm p U f := by
  have hU0 : volume U ≠ 0 := fun h => hV0 (measure_mono_null hVU h)
  have hinv : (volume V)⁻¹ ≤ ENNReal.ofReal k * (volume U)⁻¹ := by
    calc
      (volume V)⁻¹ = (volume V)⁻¹ * (volume U * (volume U)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hU0 hUt, mul_one]
      _ ≤ (volume V)⁻¹ * ((ENNReal.ofReal k * volume V) * (volume U)⁻¹) :=
        mul_le_mul_right (mul_le_mul_left hvol _) _
      _ = ((volume V)⁻¹ * volume V) * (ENNReal.ofReal k * (volume U)⁻¹) := by ring
      _ = ENNReal.ofReal k * (volume U)⁻¹ := by
        rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul]
  have hμ : (volume V)⁻¹ • volume.restrict V ≤
      ENNReal.ofReal k • ((volume U)⁻¹ • volume.restrict U) := by
    rw [smul_smul]
    refine Measure.le_iff.mpr fun s _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hinv (Measure.restrict_mono hVU le_rfl s)
  unfold avgLpNorm
  refine (eLpNorm_mono_measure _ hμ).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hk).ne', smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos hk]

/-- The passage from a ball of radius `K r` to the concentric ball of radius `r`, in the
normalized `L^p` norm: the factor is `(K^d)^{1/p}`. -/
theorem installProfile_avgLpNorm_ball (z : Vec d) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    {p : ℝ≥0∞} {c : ℝ} (hpc : (K ^ d) ^ (1 / p).toReal ≤ c)
    (f : Vec d → ℝ) :
    avgLpNorm p (eBall z r) f ≤ ENNReal.ofReal c * avgLpNorm p (eBall z (K * r)) f := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine (installProfile_avgLpNorm_subset
    (Foundations.HarnackCore.eBall_mono_radius z (le_mul_of_one_le_left hr.le hK))
    (installProfile_volume_eBall_pos z hr).ne' (installProfile_volume_eBall_ne_top z hr)
    (installProfile_volume_eBall_ne_top z (mul_pos hK0 hr)) (pow_pos hK0 d)
    (installProfile_volume_eBall_mul z hr hK0).le f).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpc) _

/-- The normalized `L²` norm from a bound for the energy integral. -/
theorem installProfile_avgLpNorm_two_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {A : ℝ}
    (hA : 0 ≤ A) (h : ∫ x in U, f x ^ 2 ≤ A ^ 2 * (volume U).toReal) :
    avgLpNorm 2 U f ≤ ENNReal.ofReal A := by
  have hvol : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hsm : (volume U)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hU0
  have hf' : MemLp f 2 ((volume U)⁻¹ • volume.restrict U) := hf.smul_measure hsm
  unfold avgLpNorm
  rw [hf'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have e : (∫ x in U, ‖f x‖ ^ (2 : ℝ≥0∞).toReal) = ∫ x in U, f x ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖f x‖ ^ (2 : ℝ≥0∞).toReal = f x ^ 2
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.toReal_ofNat]
  have hbound : (volume U).toReal⁻¹ * ∫ x in U, f x ^ 2 ≤ A ^ 2 := by
    rw [inv_mul_le_iff₀ hvol, mul_comm]
    exact h
  have h0 : 0 ≤ (volume U).toReal⁻¹ * ∫ x in U, f x ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hvol.le) (integral_nonneg fun _ => sq_nonneg _)
  refine (Real.rpow_le_rpow h0 hbound (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_two, ← Real.rpow_mul hA]
  norm_num

end IsotropicDrift.Construction

end
