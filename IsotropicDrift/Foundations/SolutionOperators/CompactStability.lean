/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Stability of coercive forms with compact perturbations

A sequence of coercive forms with a common coercivity constant may converge
only strongly. A compact perturbation converging in operator norm still gives
an eventual uniform inverse bound when the limiting full form is injective.
-/

public section

open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace IsotropicDrift.Foundations.SolutionOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem lower_bound_of_coercive (P : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ x, a * (‖x‖ * ‖x‖) ≤ P x x) (x : V) :
    a * ‖x‖ ≤ ‖P x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    exact (h x).trans ((le_abs_self _).trans ((P x).le_opNorm x))

/-- Uniform coercivity of the principal part, compactness of the limiting
perturbation, and injectivity of the limit give an eventual lower bound. -/
theorem eventually_lower_bound_of_compact [CompleteSpace V] (P D : ℕ → V →L[ℝ] V →L[ℝ] ℝ)
    (P₀ D₀ : V →L[ℝ] V →L[ℝ] ℝ)
    {a : ℝ} (ha : 0 < a) (hP : ∀ n x, a * (‖x‖ * ‖x‖) ≤ P n x x)
    (hP₀ : ∀ x, a * (‖x‖ * ‖x‖) ≤ P₀ x x)
    (hstrong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (P₀ x)))
    (hD : Tendsto D atTop (𝓝 D₀)) (hcompact : IsCompactOperator D₀)
    (hinj : ∀ x, (P₀ + D₀) x = 0 → x = 0) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, δ * ‖x‖ ≤ ‖(P n + D n) x‖ := by
  classical
  by_contra! h
  have hbad (m : ℕ) :
      ∃ n ≥ m, ∃ x : V, ‖x‖ = 1 ∧ ‖(P n + D n) x‖ < 1 / ((m : ℝ) + 1) := by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    obtain ⟨n, hn, x, hx⟩ := frequently_atTop.mp (h δ (by dsimp [δ]; positivity)) m
    have hx₁ : x ≠ 0 := by
      rintro rfl
      simp only [map_zero, norm_zero, mul_zero, lt_irrefl] at hx
    have hn₁ := norm_pos_iff.mpr hx₁
    refine ⟨n, hn, ‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₁.le), inv_mul_cancel₀ hn₁.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₁.le)]
      apply (inv_mul_lt_iff₀ hn₁).2
      rwa [mul_comm]
  choose n hn x hx herr using hbad
  have hn' : Tendsto n atTop atTop :=
    tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨m, fun k hk => hk.trans (hn k)⟩
  have hres : Tendsto (fun m => (P (n m) + D (n m)) (x m)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (herr m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let : NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hdiff : Tendsto (fun m => (D (n m) - D₀) (x m)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (by
        simpa only [sub_self] using (hD.comp hn').sub
          (tendsto_const_nhds (x := D₀))))
    simpa only [hx m, mul_one, Function.comp_apply] using (D (n m) - D₀).le_opNorm (x m)
  have hxB (m : ℕ) : x m ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx]
  have hK := hcompact.isCompact_closure_image_closedBall (f := D₀.toLinearMap) 1
  obtain ⟨y, -, k, hk, hy⟩ := hK.tendsto_subseq
    (fun m => subset_closure (Set.mem_image_of_mem D₀.toLinearMap (hxB m)))
  change Tendsto (fun j => D₀ (x (k j))) atTop (𝓝 y) at hy
  have hnk := hn'.comp hk.tendsto_atTop
  have hcoer : IsCoercive P₀ := ⟨a, ha, fun x => by rw [mul_assoc]; exact hP₀ x⟩
  let B := hcoer.continuousLinearEquivOfBilin
  let z := B.symm ((toDual ℝ V).symm (-y))
  have hz : P₀ z = -y := by
    ext v
    rw [← hcoer.continuousLinearEquivOfBilin_apply, show hcoer.continuousLinearEquivOfBilin z =
      (toDual ℝ V).symm (-y) from B.apply_symm_apply _, toDual_symm_apply]
  have hDz : Tendsto (fun j => D (n (k j)) (x (k j))) atTop (𝓝 y) := by
    convert (hdiff.comp hk.tendsto_atTop).add hy using 1
    · funext j
      simp only [Function.comp_apply, sub_apply, sub_add_cancel]
    · rw [zero_add]
  have hPx : Tendsto (fun j => P (n (k j)) (x (k j))) atTop (𝓝 (-y)) := by
    convert (hres.comp hk.tendsto_atTop).sub hDz using 1
    · funext j
      simp only [Function.comp_apply, add_apply, add_sub_cancel_right]
    · rw [zero_sub]
  have hs : Tendsto (fun j => P (n (k j)) (x (k j) - z)) atTop (𝓝 0) := by
    simpa only [map_sub, hz, sub_self, Function.comp_apply] using hPx.sub ((hstrong z).comp hnk)
  have hxlim : Tendsto (fun j => x (k j)) atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hs).div_const a
    rw [zero_div] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      (le_div_iff₀ ha).mpr (by
        rw [mul_comm]
        exact lower_bound_of_coercive _ a (hP (n (k j))) _)) ht
  have hy' : D₀ z = y := tendsto_nhds_unique (D₀.continuous.tendsto z |>.comp hxlim) hy
  have hz₀ : z = 0 := hinj z (by rw [add_apply, hz, hy', neg_add_cancel])
  have hnorm : ‖z‖ = 1 := tendsto_nhds_unique hxlim.norm (by simpa only [hx] using
    (tendsto_const_nhds (f := atTop) (x := (1 : ℝ))))
  simp only [hz₀, norm_zero, zero_ne_one] at hnorm

/-- A lower bound for the primal form also bounds its transpose when the form
is represented by an invertible operator. -/
theorem lower_bound_flip (T : V →L[ℝ] V →L[ℝ] ℝ) (A : V ≃L[ℝ] V)
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = T x y) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, δ * ‖x‖ ≤ ‖T x‖) (y : V) :
    δ * ‖y‖ ≤ ‖T.flip y‖ := by
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · rw [← hy, mul_zero]
    exact norm_nonneg _
  have h₁ : δ * ‖A.symm y‖ ≤ ‖y‖ := (h _).trans (opNorm_le_bound _ (norm_nonneg _) (by
    intro x
    rw [← hA, A.apply_symm_apply]
    exact abs_real_inner_le_norm _ _))
  have h₂ : ‖y‖ * ‖y‖ ≤ ‖T.flip y‖ * ‖A.symm y‖ := by
    calc
      ‖y‖ * ‖y‖ = ⟪A (A.symm y), y⟫_ℝ := by rw [A.apply_symm_apply, real_inner_self_eq_norm_mul_norm]
      _ ≤ ‖T.flip y‖ * ‖A.symm y‖ := by rw [hA]; exact (le_abs_self _).trans ((T.flip y).le_opNorm _)
  apply le_of_mul_le_mul_right _ hy
  calc
    δ * ‖y‖ * ‖y‖ ≤ δ * (‖T.flip y‖ * ‖A.symm y‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hδ.le
    _ = ‖T.flip y‖ * (δ * ‖A.symm y‖) := by ring
    _ ≤ ‖T.flip y‖ * ‖y‖ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)

/-- Convergent residuals at a fixed limit solution imply convergence of the
solutions whenever the operators have an eventual uniform lower bound. -/
theorem tendsto_of_residual (T : ℕ → V →L[ℝ] V →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, ∀ x, δ * ‖x‖ ≤ ‖T n x‖) (u : ℕ → V) (v : V)
    (hr : Tendsto (fun n => T n (u n - v)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hr).div_const δ
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h] with n hn
  exact (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hn _)

end IsotropicDrift.Foundations.SolutionOperators
