/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.ExtensionCore.Geometry
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Shells
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Local first-moment clearing estimate

The application of p.clearing(ii) and the two finite-measure Hölder bounds
at Section 9.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.PoincareForms

variable {d : ℕ}

private theorem eLpNorm_sub_average_le_inf {S : Set (Vec d)}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hS : volume S ≠ ⊤)
    {f : Vec d → ℝ} (hf : IntegrableOn f S) :
    eLpNorm (fun x => f x - integralAverage S f) p (volume.restrict S) ≤
      2 * ⨅ m : ℝ, eLpNorm (fun x => f x - m) p (volume.restrict S) := by
  by_cases hz : volume S = 0
  · have hμ := Measure.restrict_eq_zero.mpr hz
    simp only [hμ, eLpNorm_measure_zero, zero_le]
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro m
  have hav := avgLpNorm_sub_integralAverage_le_two_mul (pos_iff_ne_zero.mpr hz) hS.lt_top hp hf m
  rw [avgLpNorm_eq_mul_eLpNorm _ hS, avgLpNorm_eq_mul_eLpNorm _ hS,
    mul_left_comm (2 : ℝ≥0∞)] at hav
  have hne : (volume S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hS
  have hfin : (volume S)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hz
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) hfin).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hne hfin)).mp hav

/-- Clearing on the two observation balls bounds the local first moment by the
exterior gradient on any containing domain of finite volume. -/
theorem harnack_local_poincare (hd : 3 ≤ d) {Bs : Set (Label d)} {C : ℝ} (hC : 0 ≤ C)
    (hclear : ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ v : W1pFunction (eBall z (cZero d * R) \ obstacleSet Bs) (3 / 2),
        (⨅ m : ℝ, eLpNorm (fun x => v x - m) (3 / 2)
          (volume.restrict (eBall z R \ obstacleSet Bs))) ≤
          ENNReal.ofReal (C * R) * vecLpNorm (3 / 2)
            (eBall z (cZero d * R) \ obstacleSet Bs) v.grad)
    {G : Set (Vec d)} (hG : volume G ≠ ∞) {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hsub : eBall z (cZero d * R) ⊆ G) (v : H1Function G) :
    ∃ m : ℝ, (∫ x in eBall z R \ obstacleSet Bs, |v.toFun x - m|) ≤
      (2 * C * R * ((volume G) ^ (1 / 2 : ℝ)).toReal) *
        (euclideanFieldELpNormOn (G \ obstacleSet Bs) 2 v.grad).toReal := by
  let X := eBall z R \ obstacleSet Bs
  let Y := eBall z (cZero d * R) \ obstacleSet Bs
  let F := G \ obstacleSet Bs
  have hc : 1 ≤ cZero d := by
    linarith only [IsotropicDrift.Foundations.ExtensionCore.four_thirds_le_cZero hd]
  have hXY : X ⊆ Y := by
    rintro x ⟨hx, hK⟩
    exact ⟨(show vecEuclideanNorm (x - z) < _ from hx).trans_le
      (le_mul_of_one_le_left hR.le hc), hK⟩
  have hYF : Y ⊆ F := fun _ h => ⟨hsub h.1, h.2⟩
  have hXG : X ⊆ G := hXY.trans (hYF.trans sdiff_subset)
  have hYG : Y ⊆ G := hYF.trans sdiff_subset
  have hXfin : volume X ≠ ∞ := ne_top_of_le_ne_top hG (measure_mono hXG)
  have hYfin : volume Y ≠ ∞ := ne_top_of_le_ne_top hG (measure_mono hYG)
  have hYo : IsOpen Y := by
    exact IsOpen.sdiff (Foundations.HarnackCore.isOpen_eBall z
      (mul_pos (zero_lt_one.trans_le hc) hR)) isClosed_closure
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hG
  let : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.mpr hYfin
  let : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hq : ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_cast
  have hp : (3 / 2 : ℝ≥0∞) ≤ 2 := by rw [← hq, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp₁ : (1 : ℝ≥0∞) ≤ 3 / 2 := by rw [← hq]; exact ENNReal.one_le_ofReal.mpr (by norm_num)
  have hy : volume.restrict Y ≤ (volume : Measure (Vec d)).restrict G :=
    Measure.restrict_mono_set _ hYG
  let u : W1pFunction Y (3 / 2) :=
    ⟨v.toFun, v.grad, (v.memL2.mono_measure hy).mono_exponent hp,
      fun i => ((v.gradMemL2 i).mono_measure hy).mono_exponent hp,
      v.hasWeakGradient.restrict hYo hYG⟩
  let m := integralAverage X v.toFun
  have hfx : IntegrableOn v.toFun X :=
    (v.memL2.integrable (by norm_num)).mono_measure (Measure.restrict_mono_set _ hXG)
  have hf : IntegrableOn (fun x => v.toFun x - m) X := hfx.sub (integrable_const m)
  have hu : eLpNorm (fun x => v.toFun x - m) (3 / 2) (volume.restrict X) ≤
      2 * (ENNReal.ofReal (C * R) *
        eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (3 / 2) (volume.restrict Y)) :=
    (eLpNorm_sub_average_le_inf hp₁ hXfin hfx).trans
      (mul_le_mul_right (hclear z R hR u) 2)
  have hw := (v.gradMemL2.memLp_vecEuclideanNorm.mono_measure hy).aestronglyMeasurable
  have h12 : eLpNorm (fun x => v.toFun x - m) 1 (volume.restrict X) ≤
      eLpNorm (fun x => v.toFun x - m) (3 / 2) (volume.restrict X) *
        volume G ^ (1 / 3 : ℝ) := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp₁
      hf.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, show
      1 / (1 : ℝ≥0∞).toReal - 1 / (3 / 2 : ℝ≥0∞).toReal = 1 / 3 by
        norm_num [ENNReal.toReal_div]] at hh
    exact hh.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hXG) (by norm_num)) _)
  let D := euclideanFieldELpNormOn F 2 v.grad
  have h23 : eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (3 / 2) (volume.restrict Y) ≤
      D * volume G ^ (1 / 6 : ℝ) := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hw
    rw [Measure.restrict_apply_univ, show
      1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 6 by
        norm_num [ENNReal.toReal_div]] at hh
    exact hh.trans (mul_le_mul'
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hYF))
      (ENNReal.rpow_le_rpow (measure_mono hYG) (by norm_num)))
  have ht : eLpNorm (fun x => v.toFun x - m) 1 (volume.restrict X) ≤
      2 * ENNReal.ofReal (C * R) * volume G ^ (1 / 2 : ℝ) * D := calc
    _ ≤ _ := h12
    _ ≤ (2 * (ENNReal.ofReal (C * R) * (D * volume G ^ (1 / 6 : ℝ)))) * volume G ^ (1 / 3 : ℝ) :=
      mul_le_mul_left (hu.trans (mul_le_mul_right (mul_le_mul_right h23 _) _)) _
    _ = _ := by
      rw [show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num, ENNReal.rpow_add_of_nonneg _ _
        (by norm_num) (by norm_num)]
      ac_rfl
  have hD : D ≠ ∞ :=
    (v.gradMemL2.memLp_vecEuclideanNorm.mono_measure
      (Measure.restrict_mono_set _ (sdiff_subset : F ⊆ G))).eLpNorm_ne_top
  have hrpow := (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hG).ne
  have hfin : 2 * ENNReal.ofReal (C * R) * volume G ^ (1 / 2 : ℝ) * D ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (by norm_num) ENNReal.ofReal_ne_top) hrpow) hD
  have hm := ENNReal.toReal_mono hfin ht
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable] at hm
  refine ⟨m, ?_⟩
  simpa only [Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg hC hR.le), mul_assoc] using hm

end IsotropicDrift.Construction

end
