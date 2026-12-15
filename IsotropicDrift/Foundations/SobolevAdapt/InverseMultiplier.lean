/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import IsotropicDrift.Foundations.SobolevAdapt.Truncation

/-! # The inverse gauge multiplier

A positive lower bound in Section 2 of an earlier version allows
the Lipschitz chain rule for the reciprocal and gives the inverse
multiplier on `H¹₀`.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

private theorem lipschitzWith_inv_max {c : ℝ} (hc : 0 < c) :
    LipschitzWith ⟨c⁻¹ * c⁻¹, mul_nonneg (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hc.le)⟩
      (fun t : ℝ => (max c t)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : 0 < max c x := hc.trans_le (le_max_left _ _)
  have hy : 0 < max c y := hc.trans_le (le_max_left _ _)
  have hmax := (LipschitzWith.id.const_max c).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hmax
  simp only [Real.dist_eq]
  rw [inv_sub_inv' hx.ne' hy.ne', abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hx.le), abs_of_nonneg (inv_nonneg.mpr hy.le),
    abs_sub_comm (max c y)]
  calc
    (max c x)⁻¹ * |max c x - max c y| * (max c y)⁻¹ ≤ c⁻¹ * |x-y| * c⁻¹ := by
      apply mul_le_mul _ (inv_anti₀ hc (le_max_left _ _)) (inv_nonneg.mpr hy.le)
        (mul_nonneg (inv_nonneg.mpr hc.le) (abs_nonneg _))
      exact mul_le_mul (inv_anti₀ hc (le_max_left _ _)) hmax (abs_nonneg _)
        (inv_nonneg.mpr hc.le)
    _ = c⁻¹ * c⁻¹ * |x - y| := by ring

/-- Reciprocation preserves global Sobolev regularity on a finite-measure
open domain when the coefficient has a positive essential lower bound. -/
theorem exists_w1p_inv {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hp : 2 ≤ p)
    (a : W1pFunction U p) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᵐ x ∂volumeOn U, c ≤ a.toFun x) :
    ∃ v : W1pFunction U p, (v.toFun = fun x => (a.toFun x)⁻¹) ∧
      (v.grad = fun x i => -((a.toFun x) ^ 2)⁻¹ * a.grad x i) ∧ MemLpOn U ∞ v.toFun := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  let w := w1pToH1 hfin hp a
  let G (t : ℝ) := (max c t)⁻¹
  have hG := lipschitzWith_inv_max hc
  have hval : (fun x => G (a.toFun x)) =ᵐ[volumeOn U] (fun x => (a.toFun x)⁻¹) := by
    filter_upwards [ha] with x hx
    change (max c (a.toFun x))⁻¹ = _
    rw [max_eq_right hx]
  have hgrad : (fun x i => deriv G (a.toFun x) * a.grad x i) =ᵐ[volumeOn U]
      (fun x i => -((a.toFun x) ^ 2)⁻¹ * a.grad x i) := by
    filter_upwards [ha, grad_ae_zero_on_level_set hU w c] with x hx hlevel
    funext i
    rcases hx.eq_or_lt with heq | hlt
    · have hz := congrFun (hlevel heq.symm) i
      change a.grad x i = 0 at hz
      simp only [hz, mul_zero]
    · have he : G =ᶠ[𝓝 (a.toFun x)] (fun t : ℝ => t⁻¹) :=
        (lt_mem_nhds hlt).mono fun t ht => by
          change (max c t)⁻¹ = t⁻¹
          rw [max_eq_right ht.le]
      rw [he.deriv_eq, deriv_inv]
  have hweak := hasWeakGradientOn_congr_ae
    (hasWeakGradientOn_comp_lipschitz hU w hG (Or.inr hfin)) hval hgrad
  have htop : MemLpOn U ∞ (fun x => (a.toFun x)⁻¹) := by
    apply memLp_top_of_bound
      ((measurable_inv.comp_aemeasurable a.memLp.aemeasurable).aestronglyMeasurable) c⁻¹
    filter_upwards [ha] with x hx
    change ‖(a.toFun x)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hx))]
    exact inv_anti₀ hc hx
  have hg (i : Fin d) : MemLpOn U p (fun x => -((a.toFun x) ^ 2)⁻¹ * a.grad x i) := by
    have hs : MemLpOn U p (fun x => deriv G (a.toFun x) * a.grad x i) := by
      refine ((a.gradMemLp i).const_mul (c⁻¹ * c⁻¹)).mono
        (((measurable_deriv G).comp_aemeasurable a.memLp.aemeasurable).aestronglyMeasurable.mul
          (a.gradMemLp i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹ * c⁻¹)]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _)
    exact (memLp_congr_ae (hgrad.mono fun _ hx => congrFun hx i)).mp hs
  exact ⟨⟨_, _, htop.mono_exponent le_top, hg, hweak⟩, rfl, rfl, htop⟩

/-- The inverse of a `W^{1,2d}` gauge bounded below by a positive constant
multiplies `H¹₀(U)` on a finite-measure open domain. -/
theorem memH10_inv_mul {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (a : W1pFunction U (ENNReal.ofReal (2 * d)))
    {c : ℝ} (hc : 0 < c) (ha : ∀ᵐ x ∂volumeOn U, c ≤ a.toFun x) (u : H10Function U) :
    MemH10 U (fun x => (a.toFun x)⁻¹ * u.toH1Function.toFun x) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨v, hv, _, htop⟩ := exists_w1p_inv hU hfin hp a hc ha
  have h := memH10_mul hd hU hfin v htop u
  rwa [hv] at h

/-- A locally Sobolev gauge with a positive essential minimum on every
compactly contained open set has a locally Sobolev reciprocal. -/
theorem w1pLoc_inv {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (hp : 2 ≤ p) {a : Vec d → ℝ} (ha : W1pLoc U p a)
    (hpos : ∀ V : Set (Vec d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volumeOn V, c ≤ a x) :
    W1pLoc U p (fun x => (a x)⁻¹) := by
  intro V hV hVc hVU
  obtain ⟨v, hv⟩ := ha.exists_w1pFunction hV hVc hVU
  obtain ⟨c, hc, hb⟩ := hpos V hV hVc hVU
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hbound : ∀ᵐ x ∂volumeOn V, c ≤ v.toFun x := by
    filter_upwards [hv, hb] with x hx hcx
    rwa [hx]
  obtain ⟨w, hw, _, _⟩ := exists_w1p_inv hV hfin hp v hc hbound
  refine ⟨w, ?_⟩
  rw [hw]
  exact hv.mono fun x hx => congrArg Inv.inv hx

end IsotropicDrift.Foundations.SobolevAdapt
