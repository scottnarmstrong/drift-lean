/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.Ch4.Truncation
import PDEFoundation.Sobolev.WeakDerivative.Product

/-! # The distributional Sobolev product rule

The weak rule underlying the product rules, including the products in
Section 2 of an earlier version and Section 11 of an earlier version.
Both factors may initially be in `H¹`: the products of their values
and gradients are then integrable, which suffices for smooth tests.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open MeasureTheory Filter PDE
open scoped ENNReal Topology

/-- Hölder's inequality preserves strong convergence when one factor is fixed. -/
theorem tendsto_eLpNorm_mul_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hr : 0 < r) {a : α → ℝ} (ha : MemLp a p μ) {v : ℕ → α → ℝ}
    (hv : Tendsto (fun n => eLpNorm (v n) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => a x * v n x) r μ) atTop (𝓝 0) := by
  have hbound := ENNReal.Tendsto.const_mul hv (Or.inr ha.eLpNorm_ne_top)
  rw [mul_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := a) (f := v n) hr

private theorem hasWeakGradientOn_mul_ball {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 < r)
    (a u : H1Function (Metric.ball x r)) :
    HasWeakGradientOn (Metric.ball x r) (fun y => a.toFun y * u.toFun y)
      (fun y i => a.toFun y * u.grad y i + u.toFun y * a.grad y i) := by
  let hU := Ch4Infra.isOpenBoundedConvexDomain_ball x r
  let w := u.toW1pFunction
  have hhalf := half_pos hr
  have hb := Metric.closedBall_subset_ball (half_lt_self hr) (x := x)
  let f := W1pFunction.convexApproxSmoothW1p hU (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    w x hhalf
  have hval := W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hU
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) w hb hhalf
  have hgrad i := W1pFunction.tendsto_convexApproxSmoothW1p_grad_coord_eLpNorm_sub hU
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) w hb hhalf i
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hg (n : ℕ) (y : Vec d) (i : Fin d) : (f n).grad y i =
      fderiv ℝ (f n).toFun y (basisVec i) := by
    simp [f, W1pFunction.convexApproxSmoothW1p_grad_apply]
  refine HasWeakGradientOn.of_tendsto_eLpNorm (p := 1)
    (uSeq := fun n y => a.toFun y * (f n).toFun y)
    (DuSeq := fun n y i => a.toFun y * (f n).grad y i + (f n).toFun y * a.grad y i)
    (a.memL2.fun_mul u.memL2)
    (fun i => (a.memL2.fun_mul (u.gradMemL2 i)).add
      (u.memL2.fun_mul (a.gradMemL2 i)))
    (fun n => a.memL2.fun_mul (f n).memLp)
    (fun n i => (a.memL2.fun_mul ((f n).gradMemLp i)).add
      ((f n).memLp.fun_mul (a.gradMemL2 i))) ?_ ?_ ?_
  · intro n
    have hs := W1pFunction.contDiff_convexApproxSmoothW1p_toFun hU
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) w x hhalf n
    have h := a.hasWeakGradient.mul_contDiff hs
      (a.memL2.locallyIntegrable (by norm_num))
      (fun i => (a.gradMemL2 i).locallyIntegrable (by norm_num))
    convert h using 1
    · funext y
      exact mul_comm _ _
    · funext y i
      rw [hg, mul_comm (a.toFun y), add_comm]
  · refine (tendsto_eLpNorm_mul_zero (r := 1) zero_lt_one a.memL2 hval).congr fun n => ?_
    congr 1
    funext y
    exact mul_sub _ _ _
  · intro i
    have h₁ := tendsto_eLpNorm_mul_zero (r := 1) zero_lt_one a.memL2 (hgrad i)
    have h₂ := tendsto_eLpNorm_mul_zero (r := 1) zero_lt_one (a.gradMemL2 i) hval
    have hsum := h₁.add h₂
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun n => ?_)
    have heq : (fun y =>
        a.toFun y * (f n).grad y i + (f n).toFun y * a.grad y i -
        (a.toFun y * u.grad y i + u.toFun y * a.grad y i)) =
        (fun y => a.toFun y * ((f n).grad y i - u.grad y i)) +
        (fun y => a.grad y i * ((f n).toFun y - u.toFun y)) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact eLpNorm_add_le le_rfl

/-- Two `H¹` representatives obey the distributional product rule on every open set. -/
theorem hasWeakGradientOn_mul {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (a u : H1Function U) :
    HasWeakGradientOn U (fun y => a.toFun y * u.toFun y)
      (fun y i => a.toFun y * u.grad y i + u.toFun y * a.grad y i) := by
  have hl (f : Vec d → ℝ) (hf : MemLp f 1 (volumeOn U)) : LocallyIntegrableOn f U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable le_rfl)
  refine Ch4Infra.hasWeakGradientOn_of_local_ball hU
    (hl _ (a.memL2.fun_mul u.memL2))
    (fun i => hl _ ((a.memL2.fun_mul (u.gradMemL2 i)).add
      (u.memL2.fun_mul (a.gradMemL2 i)))) ?_
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Ch4Infra.exists_ball_subset hU hx
  exact ⟨r, hr, hsub, hasWeakGradientOn_mul_ball x hr
    (a.restrict Metric.isOpen_ball hsub) (u.restrict Metric.isOpen_ball hsub)⟩

/-- Weak gradients are invariant under alteration of either representative
on a restricted-volume null set. -/
theorem hasWeakGradientOn_congr_ae {d : ℕ} {U : Set (Vec d)}
    {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d} (h : HasWeakGradientOn U u Du)
    (hu : u =ᵐ[volumeOn U] v) (hg : Du =ᵐ[volumeOn U] Dv) :
    HasWeakGradientOn U v Dv := by
  intro i φ hφ hc hs
  calc
    (∫ x in U, v x * (fderiv ℝ φ x) (basisVec i)) =
      ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) :=
      integral_congr_ae (hu.mono fun x hx => by exact congrArg (· * (fderiv ℝ φ x) (basisVec i)) hx.symm)
    _ = -∫ x in U, Du x i * φ x := h i φ hφ hc hs
    _ = -∫ x in U, Dv x i * φ x := by
      congr 1
      exact integral_congr_ae (hg.mono fun x hx => by exact congrArg (fun t : Vec d => t i * φ x) hx)

end IsotropicDrift.Foundations.SobolevAdapt
