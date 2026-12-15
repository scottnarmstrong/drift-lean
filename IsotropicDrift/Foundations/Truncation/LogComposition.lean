/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A globally Lipschitz logarithm on the relevant range

Clamping the argument below a positive number gives a globally defined
Lipschitz function which agrees with the logarithm and has derivative 1/t
above the clamp. The multiplicative tests only use that range.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Truncation

/-- The logarithm with its argument clamped below a positive parameter. -/
@[expose] noncomputable def clampedLog (a : ℝ) (t : ℝ) : ℝ := Real.log (max t a)

/-- The clamped logarithm is globally Lipschitz with constant a⁻¹. -/
theorem lipschitzWith_clampedLog {a : ℝ} (ha : 0 < a) :
    LipschitzWith (Real.toNNReal a⁻¹) (clampedLog a) := by
  have h : LipschitzOnWith (Real.toNNReal a⁻¹) Real.log (Ici a) := by
    apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => x⁻¹) (fun x hx => (Real.hasDerivAt_log
        (ha.trans_le hx).ne').hasDerivWithinAt)
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans hx)),
      Real.coe_toNNReal _ (inv_nonneg.mpr ha.le)]
    exact inv_anti₀ ha hx
  refine LipschitzWith.of_dist_le_mul fun x y =>
    (h.dist_le_mul _ (le_max_right x a) _ (le_max_right y a)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.toNNReal a⁻¹).coe_nonneg
  simpa only [NNReal.coe_one, one_mul, id_eq] using
    (LipschitzWith.id.max_const a).dist_le_mul x y

/-- Above the clamp the clamped logarithm has the ordinary logarithmic derivative. -/
theorem deriv_clampedLog_of_lt {a t : ℝ} (ha : 0 < a) (ht : a < t) :
    deriv (clampedLog a) t = t⁻¹ := by
  have h : clampedLog a =ᶠ[𝓝 t] Real.log :=
    (lt_mem_nhds ht).mono fun x hx => by
      simp only [clampedLog, max_eq_left hx.le]
  rw [h.deriv_eq]
  exact (Real.hasDerivAt_log (ha.trans ht).ne').deriv

/-- The logarithm of a uniformly positive H¹ function has the usual weak gradient. -/
theorem exists_log_h1 {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (h : H1Function U) {a : ℝ} (ha : 0 < a) (hlow : ∀ x ∈ U, a < h x) :
    ∃ l : H1Function U, l.toFun = clampedLog a ∘ h.toFun ∧
      EqOn l.toFun (Real.log ∘ h.toFun) U ∧
      ∀ᵐ x ∂volume.restrict U, l.grad x = (h x)⁻¹ • h.grad x := by
  let l := SobolevAdapt.compLipschitz hU h (lipschitzWith_clampedLog ha) (Or.inr hfin)
  refine ⟨l, rfl, ?_, ?_⟩
  · intro x hx
    change Real.log (max (h x) a) = Real.log (h x)
    rw [max_eq_left (hlow x hx).le]
  · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    funext i
    change deriv (clampedLog a) (h x) * h.grad x i = (h x)⁻¹ * h.grad x i
    rw [deriv_clampedLog_of_lt ha (hlow x hx)]

end IsotropicDrift.Foundations.Truncation
