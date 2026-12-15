/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
public import PDEFoundation.Sobolev.Ch4.H10Truncation
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# Zero trace by domination

On an arbitrary bounded open set, without any trace theory: a function `z ∈ H¹(U)` with
`0 ≤ z ≤ w` almost everywhere and `w ∈ H¹₀(U)` belongs to `H¹₀(U)`. The approximants are
`min(z, φₙ) = z - (z - φₙ)₊` for smooth compactly supported `φₙ → w`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ} {U : Set (Vec d)}

/-- `H¹` representatives which agree almost everywhere have almost everywhere equal weak
gradients. -/
theorem grad_ae_eq_of_ae_eq (hU : IsOpen U) (u v : H1Function U)
    (h : u.toFun =ᵐ[volumeOn U] v.toFun) : u.grad =ᵐ[volumeOn U] v.grad := by
  have hi : ∀ i, ∀ᵐ x ∂volumeOn U, u.grad x i = v.grad x i := by
    intro i
    have hloc : ∀ f : Vec d → ℝ, MemLp f 2 (volumeOn U) → LocallyIntegrableOn f U volume :=
      fun f hf => locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable
        (by norm_num))
    exact HasWeakPartialDerivOn.ae_eq_of_ae_eq_value hU (hloc _ u.memL2) (hloc _ v.memL2)
      (hloc _ (u.gradMemL2 i)) (hloc _ (v.gradMemL2 i)) h (u.hasWeakPartialDerivOn i)
      (v.hasWeakPartialDerivOn i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- An `H¹` function which agrees almost everywhere with an `H¹₀` function has zero trace. -/
theorem memH10_of_ae_eq (hU : IsOpen U) (u : H1Function U) (w : H10Function U)
    (h : u.toFun =ᵐ[volumeOn U] w.toH1Function.toFun) : MemH10 U u.toFun := by
  have hg := grad_ae_eq_of_ae_eq hU u w.toH1Function h
  refine memH10_of_tendsto_H1 hU u (fun _ => w.toH1Function) (fun _ => ⟨w, rfl⟩) ?_ fun i => ?_
  · refine tendsto_const_nhds.congr fun _ => ?_
    symm
    rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ)) (h.mono fun x hx => by rw [hx, sub_self]),
      eLpNorm_fun_zero]
  · refine tendsto_const_nhds.congr fun _ => ?_
    symm
    rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ))
      (hg.mono fun x hx => by rw [hx, sub_self]), eLpNorm_fun_zero]

/-- Domination by a zero-trace function gives zero trace, for a pointwise nonnegative `z`. -/
private theorem memH10_of_nonneg_of_ae_le (hU : IsOpen U) (hfin : volume U ≠ ⊤)
    (z : H1Function U) (w : H10Function U) (hz : ∀ x, 0 ≤ z.toFun x)
    (hzw : ∀ᵐ x ∂volumeOn U, z.toFun x ≤ w.toH1Function.toFun x) :
    MemH10 U z.toFun := by
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    w.tendsto_approx).exists_seq_tendsto_ae
  have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
  let φ : ℕ → H10Function U := fun n =>
    H10Function.ofContDiff hU (w.approx_smooth n) (w.approx_hasCompactSupport n)
      (w.approx_support_subset n)
  have hφfun : ∀ n, (φ n).toH1Function.toFun = w.approx n := fun n => rfl
  let D : ℕ → H1Function U := fun k => z - (φ (σ k)).toH1Function
  let P : ℕ → H1Function U := fun k =>
    positivePartOpen hU (D k) 0 (memL2On_positivePart_of_finite (D k) hfin 0)
  let F : ℕ → H1Function U := fun k => z - P k
  have hFfun : ∀ k x, (F k).toFun x = z.toFun x - max (z.toFun x - w.approx (σ k) x - 0) 0 :=
    fun _ _ => rfl
  have hDfun : ∀ k x, (D k).toFun x = z.toFun x - w.approx (σ k) x := fun _ _ => rfl
  refine memH10_of_tendsto_H1 hU z F (fun k => ?_) ?_ (fun i => ?_)
  · refine ⟨toH10OfCompact hU (F k) (w.approx_support_subset (σ k))
      (w.approx_hasCompactSupport (σ k)) (fun x _ hx => ?_), rfl⟩
    have h0 : w.approx (σ k) x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hFfun, h0, sub_zero, sub_zero, max_eq_left (hz x), sub_self]
  · have h1 : Tendsto (fun k => eLpNorm (fun x => w.approx (σ k) x -
        w.toH1Function.toFun x) 2 (volumeOn U)) atTop (𝓝 0) :=
      w.tendsto_approx.comp hσt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun k => ?_)
    refine eLpNorm_mono_ae (z.memL2.aestronglyMeasurable.sub (F k).memL2.aestronglyMeasurable) ?_
    filter_upwards [hzw] with x hx
    change ‖z.toFun x - (F k).toFun x‖ ≤ _
    rw [hFfun, sub_sub_cancel, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _), abs_sub_comm]
    exact max_le ((sub_le_sub_right hx _).trans (le_abs_self _)) (abs_nonneg _)
  · let u : H1Function U := z - w.toH1Function
    have hgrad : ∀ j, Tendsto (fun k => eLpNorm (fun x => (D k).grad x j - u.grad x j) 2
        (volumeOn U)) atTop (𝓝 0) := by
      intro j
      refine ((w.tendsto_approx_grad j).comp hσt).congr fun k => ?_
      have heq : (fun x => (D k).grad x j - u.grad x j) =
          -(fun x => (fderiv ℝ (w.approx (σ k)) x) (basisVec j) - w.toH1Function.grad x j) := by
        funext x
        change (z.grad x j - (fderiv ℝ (w.approx (σ k)) x) (basisVec j)) -
          (z.grad x j - w.toH1Function.grad x j) =
          -((fderiv ℝ (w.approx (σ k)) x) (basisVec j) - w.toH1Function.grad x j)
        ring
      rw [heq, eLpNorm_neg]
      rfl
    have hval : ∀ᵐ x ∂volumeOn U, Tendsto (fun k => (D k).toFun x) atTop (𝓝 (u.toFun x)) := by
      filter_upwards [hae] with x hx
      exact tendsto_const_nhds.sub hx
    have h := tendsto_posPartGrad_eLpNorm hU hfin u D 0 hgrad hval i
    have hzero : (fun x => posPartGrad u 0 x i) =ᵐ[volumeOn U] fun _ => 0 := by
      filter_upwards [hzw] with x hx
      have hx' : x ∉ {y | (0 : ℝ) < u.toFun y} := by
        change ¬ 0 < z.toFun x - w.toH1Function.toFun x
        exact not_lt.mpr (sub_nonpos.mpr hx)
      rw [posPartGrad, Set.indicator_of_notMem hx']
      rfl
    refine h.congr fun k => ?_
    have heq : (fun x => z.grad x i - (F k).grad x i) = fun x => posPartGrad (D k) 0 x i := by
      funext x
      exact sub_sub_cancel (z.grad x i) (posPartGrad (D k) 0 x i)
    rw [heq]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hzero] with x hx
    rw [hx, sub_zero]

/-- **Zero trace by domination.** If `0 ≤ z ≤ w` almost everywhere on a bounded open set,
`z ∈ H¹(U)` and `w ∈ H¹₀(U)`, then `z ∈ H¹₀(U)`. -/
theorem memH10_of_ae_nonneg_of_ae_le (hU : IsOpen U) (hfin : volume U ≠ ⊤)
    (z : H1Function U) (w : H10Function U) (hz : ∀ᵐ x ∂volumeOn U, 0 ≤ z.toFun x)
    (hzw : ∀ᵐ x ∂volumeOn U, z.toFun x ≤ w.toH1Function.toFun x) :
    MemH10 U z.toFun := by
  let z' : H1Function U :=
    positivePartOpen hU z 0 (memL2On_positivePart_of_finite z hfin 0)
  have hz' : z'.toFun =ᵐ[volumeOn U] z.toFun := by
    filter_upwards [hz] with x hx
    change max (z.toFun x - 0) 0 = _
    rw [sub_zero, max_eq_left hx]
  obtain ⟨v, hv⟩ := memH10_of_nonneg_of_ae_le hU hfin z' w (fun x => le_max_right _ _)
    (by filter_upwards [hz', hzw] with x h1 h2; rwa [h1])
  exact memH10_of_ae_eq hU z v (hz'.symm.trans (by rw [hv]))

end IsotropicDrift.Foundations.RoughDrift
