/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorDerivative
public import IsotropicDrift.Foundations.Extension.PowerMaximal
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Localized maximal estimate for the exterior gradient

Section 4 of an earlier version. Apply the exterior Poincaré estimate (E.1)
to the classical derivative of the average in the open obstacle. All maximal
functions use data masked to the observation patch.
-/

public section

open MeasureTheory Set Metric PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

private theorem ofReal_integral_abs_le {x : Vec d} {r s : ℝ} (hs : 1 ≤ s)
    {f : Vec d → ℝ} (hf : IntegrableOn f (euclideanBall x r ∩ E)) :
    ENNReal.ofReal (∫ y in euclideanBall x r ∩ E, |f y|) ≤
      eLpNorm f (ENNReal.ofReal s) (volumeOn (euclideanBall x r ∩ E)) *
        volume (euclideanBall x r) ^ (1 - 1 / s) := by
  let S := euclideanBall x r ∩ E
  rw [ofReal_integral_eq_lintegral_ofReal hf.abs
    (Eventually.of_forall (fun y => abs_nonneg (f y)))]
  simp_rw [← Real.enorm_eq_ofReal_abs]
  rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞))
    (q := ENNReal.ofReal s) (ENNReal.one_le_ofReal.mpr hs) hf.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (zero_le_one.trans hs),
    Measure.restrict_apply_univ] at h
  refine h.trans ?_
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow (measure_mono inter_subset_left)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hle : 1 / s ≤ 1 := (div_le_iff₀ hs₀).mpr (by simpa only [one_mul] using hs)
  exact sub_nonneg.mpr hle

/-- Pointwise maximal bound for the derivative of E.6. The scalar
oscillation inequality is E.1 on the two indicated balls. -/
theorem enorm_fderiv_exteriorFill_le_powerBallMaximal
    {x : Vec d} {V : Set (Vec d)} {u G : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hx : x ∉ closure E)
    {K : ℝ≥0} (hlip : LipschitzWith K η) (hη : ContDiff ℝ 1 η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hD : DifferentiableAt ℝ (exteriorDepth E) x)
    (hu : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E))
    {s A P : ℝ} (hs : 1 ≤ s) (hA : 0 < A) (hP : 0 ≤ P)
    (hobs : euclideanBall x (3 * A * exteriorDepth E x) ⊆ V)
    (hG : AEStronglyMeasurable G (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E)))
    (hosc : ∃ a : ℝ,
      eLpNorm (fun y => u y - a) (ENNReal.ofReal s)
          (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
        ENNReal.ofReal (P * exteriorDepth E x) *
          eLpNorm G (ENNReal.ofReal s)
            (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) :
    ‖fderiv ℝ (exteriorFill E η u) x‖ₑ ≤
      (ENNReal.ofReal
        (((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) /
          (θ / (6 : ℝ) ^ d)) * (1 + (θ / (6 : ℝ) ^ d)⁻¹) * P) *
        ENNReal.ofReal (A ^ d) ^ (1 / s)) *
        powerBallMaximal s ((V ∩ E).indicator G) x := by
  let t := exteriorDepth E x
  let L := θ / (6 : ℝ) ^ d
  let C := ((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / L) * (1 + L⁻¹)
  let B := euclideanBall x (3 * t)
  let B' := euclideanBall x (3 * A * t)
  let v := volume B
  let v' := volume B'
  let M := powerBallMaximal s ((V ∩ E).indicator G) x
  have ht : 0 < t := exteriorDepth_pos hne hx
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h3 : 0 < 3 * t := by positivity
  have h3' : 0 < 3 * A * t := by positivity
  have hv : 0 < v.toReal := volume_euclideanBall_toReal_pos _ h3
  have hv₀ : v ≠ 0 := (volume_euclideanBall_pos _ h3).ne'
  have hvt : v ≠ ⊤ := volume_euclideanBall_ne_top _ h3.le
  have ht₀ : ENNReal.ofReal t ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; exact ht.not_ge
  have hsub : B ⊆ euclideanBall x (4 * t) := euclideanBall_subset_of_center_norm_add_le
    h3 (by positivity) (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      linarith)
  have hfin : volume (B ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hvt (measure_mono inter_subset_left)
  obtain ⟨a, ha⟩ := hosc
  have huint : IntegrableOn (fun y => u y - a) (B ∩ E) := by
    simpa only [Pi.sub_def] using (hu.mono_set (inter_subset_inter_left _ hsub)).sub
      (integrableOn_const (C := a) hfin)
  have hloc := ofReal_integral_abs_le hs huint
  have hx' : x ∈ B' := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt h3', sub_self,
      vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact h3'
  have hlocG := eLpNorm_restrict_le_powerBallMaximal h3' hs₀ hx'
    ((isOpen_euclideanBall _ _).measurableSet.inter hE) inter_subset_left
    (inter_subset_inter_left _ hobs) hG
  have hv' : v' = ENNReal.ofReal (A ^ d) * v := by
    change volume B' = _
    dsimp only [B', v, B]
    rw [volume_euclideanBall_eq_unit_mul_of_pos x h3',
      volume_euclideanBall_eq_unit_mul_of_pos x h3, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hA.le _), ← mul_pow]
    congr 3
    ring
  have hd := (norm_fderiv_exteriorFill_le a hne hE hx hlip hη hbounds hone hzero
    hθ hdens hD hu).2
  have hform :
      ((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t) / (L * v.toReal) * (1 + L⁻¹) =
        C * t⁻¹ * v.toReal⁻¹ := by
    dsimp [C]
    ring
  rw [hform] at hd
  have hcoef : ENNReal.ofReal (C * t⁻¹ * v.toReal⁻¹) =
      ENNReal.ofReal C * (ENNReal.ofReal t)⁻¹ * v⁻¹ := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC (inv_nonneg.mpr ht.le)),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_inv_of_pos hv,
      ENNReal.ofReal_toReal hvt]
  have hmass := hloc.trans (mul_le_mul_left (ha.trans (mul_le_mul_right hlocG _)) _)
  change ENNReal.ofReal (∫ y in B ∩ E, |u y - a|) ≤
    ENNReal.ofReal (P * t) * (v' ^ (1 / s) * M) * v ^ (1 - 1 / s) at hmass
  have hd' := ENNReal.ofReal_le_ofReal hd
  rw [ofReal_norm, ENNReal.ofReal_mul (show 0 ≤ C * t⁻¹ * v.toReal⁻¹ by positivity),
    hcoef] at hd'
  have hbound := hd'.trans (mul_le_mul_right hmass _)
  rw [ENNReal.ofReal_mul hP, hv', ENNReal.mul_rpow_of_nonneg _ _
    (one_div_nonneg.mpr hs₀.le)] at hbound
  refine hbound.trans_eq ?_
  have hvpow : v ^ (1 / s) * v ^ (1 - 1 / s) = v := by
    rw [← ENNReal.rpow_add _ _ hv₀ hvt, show 1 / s + (1 - 1 / s) = 1 by ring,
      ENNReal.rpow_one]
  have htinv : (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t = 1 :=
    ENNReal.inv_mul_cancel ht₀ ENNReal.ofReal_ne_top
  have hvinv : v⁻¹ * v = 1 := ENNReal.inv_mul_cancel hv₀ hvt
  change _ = (ENNReal.ofReal (C * P) * ENNReal.ofReal (A ^ d) ^ (1 / s)) * M
  rw [ENNReal.ofReal_mul hC]
  calc
    _ = (ENNReal.ofReal C * ENNReal.ofReal P * ENNReal.ofReal (A ^ d) ^ (1 / s) * M) *
        ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t) *
        (v⁻¹ * (v ^ (1 / s) * v ^ (1 - 1 / s))) := by ac_rfl
    _ = _ := by rw [htinv, hvpow, hvinv, mul_one, mul_one]

end IsotropicDrift.Foundations.Extension
