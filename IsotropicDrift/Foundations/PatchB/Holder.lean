/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolevSmooth
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.Holder
import PDEFoundation.Ambient.EuclideanNorm

/-!
# Hölder estimate for the drift term

The estimate `|∫_D (z 𝐯)·G| ≤ ‖z‖_{L^{2*}(D)} ‖𝐯‖_{L^{2d}(D)} |D|^{1/(2d)} ‖G‖_{L²(D)}`.
-/

public section

open MeasureTheory PDE IsotropicDrift.Construction
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

variable {d : ℕ}

/-- Hölder with exponents `(2*, 2d, ...)`: `|∫_D (z 𝐯)·G| ≤ ‖z‖_{L^{2*}(D)} ‖𝐯‖_{L^{2d}(D)} |D|^{1/(2d)} ‖G‖_{L²(D)}`. -/
theorem abs_integral_smul_dot_le (hd : 3 ≤ d) {D : Set (Vec d)} (_hD : MeasurableSet D)
    (hDfin : volume D ≠ ⊤) {z : Vec d → ℝ} {vv G : Vec d → Vec d}
    (hz : MemLp z (sobolevTwoStar d) (volume.restrict D))
    (hvv : VecMemLp (2 * d : ℕ) D vv) (hG : VecMemLp 2 D G) :
    |∫ x in D, vecDot (z x • vv x) (G x)| ≤
      (eLpNorm z (sobolevTwoStar d) (volume.restrict D)).toReal *
        ((vecLpNorm (2 * d : ℕ) D vv).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
          (vecLpNorm 2 D G).toReal := by
  set ν : Measure (Vec d) := volume.restrict D with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hDfin.lt_top⟩
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hgm : MemLp (fun x => vecEuclideanNorm (vv x)) (2 * d : ℕ) ν :=
    RoughGradient.memLp_vecEuclideanNorm hvv
  have hhm : MemLp (fun x => vecEuclideanNorm (G x)) 2 ν :=
    RoughGradient.memLp_vecEuclideanNorm hG
  have hzn : MemLp (fun x => ‖z x‖) (sobolevTwoStar d) ν := hz.norm
  set g : Vec d → ℝ := fun x => vecEuclideanNorm (vv x) with hg
  set h : Vec d → ℝ := fun x => vecEuclideanNorm (G x) with hh
  set f : Vec d → ℝ := fun x => ‖z x‖ with hf
  -- exponents
  have hs : (sobolevTwoStar d : ℝ≥0∞) = ENNReal.ofReal (2 * d / ((d : ℝ) - 2)) := by
    rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd, sobolevConjugate, mul_comm]
  have hT : Real.HolderTriple (2 * d / ((d : ℝ) - 2)) (d : ℝ) 2 := by
    refine ⟨?_, div_pos (by linarith) hd2, hd0⟩
    rw [inv_div]
    field_simp
    ring
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * d / ((d : ℝ) - 2))) (ENNReal.ofReal (d : ℝ))
      2 := by
    simpa only [ENNReal.ofReal_ofNat] using hT.ennrealOfReal
  have hdr : ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) := ENNReal.ofReal_natCast d
  rw [hdr] at this
  rw [hs] at hzn
  have hgd : MemLp g d ν := hgm.mono_exponent (by
    rw [show ((2 * d : ℕ) : ℝ≥0∞) = 2 * d by push_cast; rfl]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  -- first Hölder
  have h1 : eLpNorm (f * g) 2 ν ≤ eLpNorm f (ENNReal.ofReal (2 * d / ((d : ℝ) - 2))) ν *
      eLpNorm g d ν := by
    simpa only [smul_eq_mul] using eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * d / ((d : ℝ) - 2)))
      (q := (d : ℝ≥0∞)) (r := 2) hzn.aestronglyMeasurable hgd.aestronglyMeasurable
  have hfg : MemLp (f * g) 2 ν := 
    h1.trans_lt (ENNReal.mul_lt_top hzn.eLpNorm_lt_top hgd.eLpNorm_lt_top)
  -- second Hölder
  have h2 : |∫ x, (f * g) x * h x ∂ν| ≤ (eLpNorm (f * g) 2 ν).toReal * (eLpNorm h 2 ν).toReal :=
    RoughDrift.abs_integral_mul_le (p := 2) (q := 2) hfg hhm
  have hint : Integrable (fun x => (f * g) x * h x) ν := hfg.integrable_mul hhm
  have h3 : |∫ x in D, vecDot (z x • vv x) (G x)| ≤ ∫ x, (f * g) x * h x ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have hc := abs_vecDot_le_vecEuclideanNorm_mul (z x • vv x) (G x)
    have hn : vecEuclideanNorm (z x • vv x) = ‖z x‖ * vecEuclideanNorm (vv x) := by
      rw [vecEuclideanNorm_smul, Real.norm_eq_abs]
    simpa only [Pi.mul_apply, hn, hf, hg, hh] using hc
  have h4 : (eLpNorm (f * g) 2 ν).toReal ≤
      (eLpNorm f (sobolevTwoStar d) ν).toReal * (eLpNorm g d ν).toReal := by
    rw [← ENNReal.toReal_mul, hs]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hzn.eLpNorm_ne_top hgd.eLpNorm_ne_top) h1
  have h5 : (eLpNorm g d ν).toReal ≤
      (eLpNorm g (2 * d : ℕ) ν).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ))) := by
    have hle : (d : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : d ≤ 2 * d)
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hgm.aestronglyMeasurable
    rw [hν, Measure.restrict_apply_univ] at this
    have hfin : eLpNorm g (2 * d : ℕ) ν ≠ ⊤ := hgm.eLpNorm_ne_top
    have hex : 1 / ((d : ℝ≥0∞).toReal) - 1 / (((2 * d : ℕ) : ℝ≥0∞).toReal) = 1 / (2 * (d : ℝ)) := by
      rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      push_cast
      field_simp
      ring
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (ENNReal.rpow_ne_top_of_nonneg
      (by
        rw [show (1 : ℝ) / ((d : ℝ≥0∞).toReal) - 1 / (((2 * d : ℕ) : ℝ≥0∞).toReal) = _ from hex]
        positivity) hDfin)) this
    rw [ENNReal.toReal_mul, hex, ← ENNReal.toReal_rpow] at this
    exact this
  have hV : 0 ≤ (volume D).toReal ^ (1 / (2 * (d : ℝ))) := by positivity
  calc _ ≤ _ := h3
    _ ≤ |∫ x, (f * g) x * h x ∂ν| := le_abs_self _
    _ ≤ _ := h2
    _ ≤ ((eLpNorm f (sobolevTwoStar d) ν).toReal * (eLpNorm g d ν).toReal) *
        (eLpNorm h 2 ν).toReal := by gcongr
    _ ≤ (eLpNorm z (sobolevTwoStar d) ν).toReal *
        ((eLpNorm g (2 * d : ℕ) ν).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
          (eLpNorm h 2 ν).toReal := by
      rw [hf, eLpNorm_norm z hz.aestronglyMeasurable]
      gcongr

end IsotropicDrift.Foundations.PatchB
