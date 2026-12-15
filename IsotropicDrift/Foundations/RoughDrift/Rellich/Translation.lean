/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quantitative approximation for Rellich compactness

The translation estimate for smooth test functions.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

/-- The integral of a product is the real inner product of its two `L²` classes. -/
theorem integral_mul_eq_inner_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

/-- An `L²` bound for a parameter integral, by testing it against itself and
applying Fubini and Cauchy–Schwarz. -/
theorem lpNorm_integral_le {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} {μ : Measure X} [SFinite ν] [SFinite μ]
    {F : T → X → ℝ} {g : X → ℝ} {b : T → ℝ}
    (hg : MemLp g 2 μ) (hF : ∀ t, MemLp (F t) 2 μ)
    (hprod : Integrable (fun z : T × X => g z.2 * F z.1 z.2) (ν.prod μ))
    (hgF : ∀ x, g x = ∫ t, F t x ∂ν) (hb : Integrable b ν)
    (hbound : ∀ t, lpNorm (F t) 2 μ ≤ b t) :
    lpNorm g 2 μ ≤ ∫ t, b t ∂ν := by
  have hsquare : (lpNorm g 2 μ) ^ 2 = ∫ x, g x * g x ∂μ := by
    rw [integral_mul_eq_inner_toLp hg hg, real_inner_self_eq_norm_sq, Lp.norm_toLp]
    rw [toReal_eLpNorm]
  have hswap :
      (∫ x, g x * g x ∂μ) = ∫ t, ∫ x, g x * F t x ∂μ ∂ν := by
    rw [integral_integral_swap hprod]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change g x * g x = ∫ t, g x * F t x ∂ν
      rw [integral_const_mul, ← hgF]
  have hle : (lpNorm g 2 μ) ^ 2 ≤ lpNorm g 2 μ * (∫ t, b t ∂ν) := by
    rw [hsquare, hswap, ← integral_const_mul]
    refine integral_mono_ae hprod.integral_prod_left (hb.const_mul _) ?_
    exact ae_of_all _ fun t => calc
      (∫ x, g x * F t x ∂μ) = inner ℝ (hg.toLp g) ((hF t).toLp (F t)) :=
        integral_mul_eq_inner_toLp hg (hF t)
      _ ≤ ‖hg.toLp g‖ * ‖(hF t).toLp (F t)‖ := real_inner_le_norm _ _
      _ ≤ lpNorm g 2 μ * b t := by
        simpa only [Lp.norm_toLp, ← toReal_eLpNorm] using
          mul_le_mul_of_nonneg_left (hbound t) (lpNorm_nonneg (f := g) (p := 2) (μ := μ))
  by_cases hzero : lpNorm g 2 μ = 0
  · rw [hzero]
    exact integral_nonneg fun t => (lpNorm_nonneg (f := F t) (p := 2) (μ := μ)).trans (hbound t)
  · exact (mul_le_mul_iff_of_pos_left (lt_of_le_of_ne lpNorm_nonneg (Ne.symm hzero))).mp
      (by simpa only [pow_two] using hle)

variable {d : ℕ}

open PDE

private theorem lpNorm_apply_le {D : Vec d → (Vec d →L[ℝ] ℝ)}
    (hD : MemLp D 2 volume) (y : Vec d) (hDy : AEStronglyMeasurable (fun x => D x y) volume) :
    lpNorm (fun x => D x y) 2 volume ≤ ‖y‖ * lpNorm D 2 volume := by
  have hm : MemLp (‖y‖ • D) 2 volume := hD.const_smul _
  calc
    lpNorm (fun x => D x y) 2 volume ≤ lpNorm (‖y‖ • D) 2 volume := by
      simp only [← toReal_eLpNorm]
      refine ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono hDy fun x => ?_)
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg y), mul_comm]
      exact (D x).le_opNorm y
    _ = _ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg y)]

private theorem translate_sub_eq_integral {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Vec d) :
    f (x + y) - f x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • y) y := by
  let F := fun t : ℝ => fderiv ℝ f (x + t • y) y
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • y)) (F t) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const y).const_add x)
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
  have hFC : Continuous F :=
    ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
    (fun s : ℝ => f (x + s • y)) (funext fun t => (hder t).deriv)
    (fun t _ => (hder t).differentiableAt) hFC.continuousOn
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  simpa only [one_smul, zero_smul, add_zero] using hFTC.symm

private theorem lpNorm_fderiv_translate_apply_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v y : Vec d) :
    lpNorm (fun x => fderiv ℝ f (x + v) y) 2 volume ≤
      ‖y‖ * lpNorm (fderiv ℝ f) 2 volume := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have htrans : MeasurePreserving (fun x : Vec d => x + v) volume volume :=
    measurePreserving_add_right volume v
  have hm : MemLp (fderiv ℝ f) 2 volume :=
    hD.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hnorm :
      lpNorm (fderiv ℝ f ∘ fun x => x + v) 2 volume = lpNorm (fderiv ℝ f) 2 volume := by
    simp only [← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hD.aestronglyMeasurable htrans)
  rw [← hnorm]
  exact lpNorm_apply_le (hm.comp_measurePreserving htrans) y
    (((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable)

/-- Translating a compactly supported \(C^1\) function costs at most the
translation length times the \(L^2\) norm of the Fréchet derivative. -/
theorem lpNorm_translate_sub_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (y : Vec d) :
    lpNorm (fun x => f (x + y) - f x) 2 volume ≤
      ‖y‖ * lpNorm (fderiv ℝ f) 2 volume := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F := fun (t : ℝ) (x : Vec d) => fderiv ℝ f (x + t • y) y
  let g := fun x : Vec d => f (x + y) - f x
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hDc : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  have hgC : Continuous g := (hf.continuous.comp (continuous_id.add continuous_const)).sub
    hf.continuous
  have hgK : HasCompactSupport g :=
    (hc.comp_homeomorph (Homeomorph.addRight y)).sub hc
  have hgF (x : Vec d) : g x = ∫ t, F t x ∂ν := translate_sub_eq_integral hf x y
  let B := ‖y‖ * lpNorm (fderiv ℝ f) 2 (volume : Measure (Vec d))
  have hFbound (t : ℝ) : lpNorm (F t) 2 volume ≤ B :=
    lpNorm_fderiv_translate_apply_le hf hc (t • y) y
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD
  have hprod : Integrable (fun z : ℝ × Vec d => g z.2 * F z.1 z.2) (ν.prod volume) := by
    have hcont : Continuous (fun z : ℝ × Vec d => g z.2 * F z.1 z.2) := by
      apply (hgC.comp continuous_snd).mul
      exact (hD.comp (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    have hmajor := ((hgC.integrable_of_hasCompactSupport (μ := volume) hgK).norm.const_mul
      (M * ‖y‖)).comp_snd ν
    refine hmajor.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm (M * ‖y‖)]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ f (z.2 + z.1 • y)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg y))) (norm_nonneg _)
  have hfLp (t : ℝ) : MemLp (F t) 2 volume :=
    ((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hc.fderiv_apply ℝ y).comp_homeomorph (Homeomorph.addRight (t • y)))
  refine (lpNorm_integral_le (hgC.memLp_of_hasCompactSupport hgK) hfLp hprod hgF
    (integrable_const B) hFbound).trans_eq ?_
  simp [ν, B, Measure.real, Real.volume_Ioc]

end IsotropicDrift.Foundations.RoughDrift.Rellich
