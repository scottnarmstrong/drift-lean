/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two `L^p` facts used in the local-factor argument

Absolute continuity of the `L^p` norm along sets which every point eventually leaves, and the
Cauchy--Schwarz inequality for two functions of `L²`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If almost every point eventually leaves the measurable sets `A n`, the `L^p` norms of
`1_{A n} f` tend to zero, for finite `p ≠ 0`. -/
theorem localFactor_tendsto_eLpNorm_indicator {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {f : X → ℝ} (hf : MemLp f p μ) {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (hleave : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n => eLpNorm ((A n).indicator f) p μ) atTop (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmeas (n : ℕ) : AEStronglyMeasurable ((A n).indicator f) μ :=
    hf.aestronglyMeasurable.indicator (hA n)
  have heq (n : ℕ) : eLpNorm ((A n).indicator f) p μ =
      (∫⁻ x, ‖(A n).indicator f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hmeas n)
  simp_rw [heq]
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.eLpNorm_lt_top).ne
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(A n).indicator f x‖ₑ ^ p.toReal ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p.toReal)
      (fun n => (hmeas n).enorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) hfin ?_
    · exact ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self _ _) hq.le
    · filter_upwards [hleave] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      rw [indicator_of_notMem hn, enorm_zero, ENNReal.zero_rpow_of_pos hq]
  rw [lintegral_zero] at hlim
  have h := hlim.ennrpow_const (1 / p.toReal)
  rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] at h

/-- Cauchy--Schwarz for two real functions of `L²`. -/
theorem localFactor_integral_mul_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The square of the `L²` norm of a real function of `L²` is the integral of its square. -/
theorem localFactor_sq_eLpNorm_two {f : X → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x * f x ∂μ := by
  have h := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [L2.inner_def, Lp.norm_toLp] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]

end IsotropicDrift.LocalFactor
