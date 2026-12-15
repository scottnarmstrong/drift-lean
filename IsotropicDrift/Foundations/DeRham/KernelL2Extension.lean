/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BoundedKernel
public import IsotropicDrift.Foundations.DeRham.CompactApproximation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Extending the quadratic estimate to compact measurable inputs

The absolute bound of each positive truncation gives continuity in the
simultaneous (L^1,L^2) approximation from `CompactApproximation`. Its
size may depend on the truncation, while the final (L^2) bound keeps
the original uniform constant.

This is used for the estimate of the cancelled affine kernel.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Pointwise (L^1)-to-value estimate for a bounded real kernel. -/
theorem abs_kernelIntegral_le_eLpNorm_one {d : ℕ} {K : Vec d → Vec d → ℝ}
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f : Vec d → ℝ} (hf : Integrable f) (x : Vec d) :
    ‖kernelIntegral K f x‖ₑ ≤ ENNReal.ofReal B * eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← lintegral_const_mul'' _ hf.aestronglyMeasurable.enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  change ‖K x y * f y‖ₑ ≤ ENNReal.ofReal B * ‖f y‖ₑ
  rw [enorm_mul, Real.enorm_eq_ofReal_abs (K x y)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB x y)) _

/-- Bounds on smooth input extend to compact (L^2) data on every
finite-volume observation set. -/
theorem eLpNorm_kernelIntegral_le_of_smooth {d : ℕ}
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {D : Set (Vec d)}
    (hD : volume D < ⊤)
    {L : ℝ≥0∞} (hL : L < ⊤)
    (hSmooth : ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      eLpNorm (kernelIntegral K f) 2 (volume.restrict D) ≤ L * eLpNorm f 2 volume)
    {f : Vec d → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hfc : HasCompactSupport f) :
    eLpNorm (kernelIntegral K f) 2 (volume.restrict D) ≤ L * eLpNorm f 2 volume := by
  obtain ⟨C, hC, happrox⟩ := exists_smooth_approx_eLpNorm_one_two hf₂ hfc
  let μ := (volume : Measure (Vec d)).restrict D
  let P := ENNReal.ofReal B * (volume D) ^ ((1 : ℝ) / 2)
  have hP : P < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD.ne)
  have hnear {u : Vec d → ℝ} (hu : Integrable u) :
      eLpNorm (kernelIntegral K u) 2 μ ≤ P * eLpNorm u 1 volume := by
    let M := ENNReal.ofReal B * eLpNorm u 1 volume
    have hm : AEStronglyMeasurable (kernelIntegral K u) μ :=
      (measurable_kernelIntegral_of_integrable hK hu).aestronglyMeasurable
    have hmono := eLpNorm_mono_enorm (p := 2) hm (g := fun _ => M)
      (fun x => by simpa only [enorm_eq_self] using abs_kernelIntegral_le_eLpNorm_one hB hu x)
    refine hmono.trans_eq ?_
    rw [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
      enorm_eq_self, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
    dsimp only [M, P]
    ac_rfl
  have hV : L + P * C < ⊤ := ENNReal.add_lt_top.mpr ⟨hL, ENNReal.mul_lt_top hP hC⟩
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  let δ : ℝ := (e : ℝ) / ((L + P * C).toReal + 1)
  have hδ : 0 < δ := div_pos (by exact_mod_cast he) (by positivity)
  obtain ⟨g, hgc, hg, hd₂, hd₁⟩ := happrox δ hδ
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hdi : Integrable (f - g) := hf.sub hgi
  have hg₂ : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hfg : g + (f - g) = f := by ext x; simp [Pi.add_apply, Pi.sub_apply]
  have hdecomp : kernelIntegral K f = kernelIntegral K g + kernelIntegral K (f - g) := by
    funext x
    calc
      _ = kernelIntegral K (g + (f - g)) x := congrArg (fun u => kernelIntegral K u x) hfg.symm
      _ = _ := kernelIntegral_add hK hB hgi hdi x
  have hg_le : eLpNorm g 2 volume ≤ eLpNorm f 2 volume + ENNReal.ofReal δ := by
    have heq : g = f + (g - f) := by ext x; simp [Pi.add_apply, Pi.sub_apply]
    calc
      _ ≤ eLpNorm f 2 volume + eLpNorm (g - f) 2 volume := by
        conv_lhs => rw [heq]
        exact eLpNorm_add_le (by norm_num)
      _ ≤ _ := by rw [eLpNorm_sub_comm]; exact add_le_add_right hd₂ _
  have hbound : (L + P * C) * ENNReal.ofReal δ ≤ (e : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hV.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have heq : ((L + P * C).toReal + 1) * δ = (e : ℝ) := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (by positivity)]
    linarith only [heq, hδ]
  calc
    _ ≤ eLpNorm (kernelIntegral K g) 2 μ + eLpNorm (kernelIntegral K (f - g)) 2 μ := by
      rw [hdecomp]
      exact eLpNorm_add_le (by norm_num)
    _ ≤ L * (eLpNorm f 2 volume + ENNReal.ofReal δ) + P * (C * ENNReal.ofReal δ) :=
      add_le_add ((hSmooth hg hgc).trans (mul_le_mul_right hg_le _))
        ((hnear hdi).trans (mul_le_mul_right hd₁ _))
    _ = L * eLpNorm f 2 volume + (L + P * C) * ENNReal.ofReal δ := by
      rw [mul_add, add_mul, ← mul_assoc P C, add_assoc]
    _ ≤ _ := add_le_add_right hbound _

end IsotropicDrift.Foundations.DeRham
