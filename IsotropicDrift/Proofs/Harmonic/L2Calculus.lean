/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import PDEFoundation.Euler.L2Limit
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scalar `L²` bookkeeping for the energy estimate

The real number `l2n μ f = ‖f‖_{L²(μ)}` and the three rules used in Section 8:
monotonicity, the triangle inequality and Cauchy–Schwarz, together with the value of
the norm of a constant times an indicator.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- The real-valued `L²` norm. -/
@[expose] noncomputable def l2n (μ : Measure α) (f : α → ℝ) : ℝ := (eLpNorm f 2 μ).toReal

theorem l2n_nonneg (f : α → ℝ) : 0 ≤ l2n μ f := ENNReal.toReal_nonneg

theorem l2n_mono {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (h : ∀ᵐ y ∂μ, |f y| ≤ g y) :
    l2n μ f ≤ l2n μ g := by
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf ?_)
  filter_upwards [h] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hy.trans (le_abs_self _)

theorem l2n_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2n μ (fun y => f y + g y) ≤ l2n μ f + l2n μ g := by
  unfold l2n
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) (by norm_num))

theorem l2n_const_mul {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    l2n μ (fun y => c * f y) = c * l2n μ f := by
  unfold l2n
  have := eLpNorm_const_smul (μ := μ) (p := 2) c f
  change eLpNorm (c • f) 2 μ = _ at this
  change (eLpNorm (c • f) 2 μ).toReal = _
  rw [this, ENNReal.toReal_mul, Real.enorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]

theorem abs_integral_mul_le_l2n {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ y, f y * g y ∂μ| ≤ l2n μ f * l2n μ g :=
  PDE.abs_integral_mul_le_eLpNorm_two hf hg

theorem l2n_sq {f : α → ℝ} (hf : MemLp f 2 μ) : l2n μ f ^ 2 = ∫ y, f y ^ 2 ∂μ := by
  unfold l2n
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal
    (by positivity)]
  have h0 : 0 ≤ ∫ y, ‖f y‖ ^ (2 : ENNReal).toReal ∂μ := integral_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs, Real.rpow_two]
  norm_num

theorem l2n_indicator_const (V : Set α) (hV : MeasurableSet V) {c : ℝ} (hc : 0 ≤ c) :
    l2n μ (V.indicator fun _ => c) = c * (μ V).toReal ^ (1 / 2 : ℝ) := by
  unfold l2n
  rw [eLpNorm_indicator_const hV.nullMeasurableSet (by norm_num) (by norm_num), ENNReal.toReal_mul,
    Real.enorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_rpow]

end IsotropicDrift.Construction

end
