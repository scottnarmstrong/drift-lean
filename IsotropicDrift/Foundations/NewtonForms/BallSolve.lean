/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Geometry.EuclideanBall.Basic
import IsotropicDrift.Foundations.NewtonGreen.PoissonEnergy
import IsotropicDrift.Foundations.RoughDrift.Graph
import IsotropicDrift.Foundations.RoughDrift.Principal
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-! # The Poisson problem `-Δ w = f` in `H¹₀` of a ball

Existence for every `L²` source, differences of solutions, uniqueness of the
gradient, and the energy estimate in `L²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.NewtonForms

open PDE RoughDrift

variable {d : ℕ}

private theorem weak_one_iff {U : Set (Vec d)} (u : H1Function U) (f : Vec d → ℝ)
    (hf : MemL2On U f) :
    IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U u f 0 ↔
      ∀ φ : H10Function U, (∫ x in U, vecDot (u.grad x) (φ.grad x)) =
        ∫ x in U, f x * φ.toFun x := by
  have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have hzero (φ : H10Function U) :
      (∫ x in U, vecDot ((0 : Vec d → Vec d) x) (φ.grad x)) = 0 := by
    simp [vecDot]
  constructor
  · intro h φ
    have h' := (h φ).2
    simp only [hone] at h'
    rw [hzero, sub_zero] at h'
    exact h'
  · intro h φ
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [hone]
      exact integrableOn_vecDot_of_memVectorL2On u.gradMemL2 φ.toH1Function.gradMemL2
    · exact integrableOn_mul_of_memL2On hf φ.toH1Function.memL2
    · simp [vecDot]
    · simp only [hone]
      rw [hzero, sub_zero]
      exact h φ

/-- Differences of `H¹₀` solutions solve the equation of the difference of the
sources. -/
theorem exists_h10_poisson_sub {U : Set (Vec d)} (hU : IsOpen U) {f g : Vec d → ℝ}
    (hf : MemL2On U f) (hg : MemL2On U g) (u v : H10Function U)
    (hu : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U u.toH1Function f 0)
    (hv : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U v.toH1Function g 0) :
    ∃ w : H10Function U,
      (∀ᵐ x ∂volumeOn U, w.grad x = u.grad x - v.grad x) ∧
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U w.toH1Function
        (fun x => f x - g x) 0 := by
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hU
    (toH10HilbertGraph hU u - toH10HilbertGraph hU v)
  have hgrad : ∀ᵐ x ∂volumeOn U, w.grad x = u.grad x - v.grad x := by
    have h := congrArg (h10Gradient hU) hw
    rw [map_sub, h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph,
      h10Gradient_toH10HilbertGraph] at h
    filter_upwards [w.gradMemL2.coeFn_toHilbertVectorLp,
      u.gradMemL2.coeFn_toHilbertVectorLp, v.gradMemL2.coeFn_toHilbertVectorLp,
      Lp.coeFn_sub u.gradMemL2.toHilbertVectorLp v.gradMemL2.toHilbertVectorLp]
      with x h₁ h₂ h₃ h₄
    rw [h, h₄, Pi.sub_apply, h₂, h₃] at h₁
    exact (congrArg HilbertVec.toVec h₁).symm
  refine ⟨w, hgrad, (weak_one_iff w.toH1Function (fun x => f x - g x)
    (hf.sub hg)).mpr fun φ => ?_⟩
  have h₁ := (weak_one_iff u.toH1Function f hf).mp hu φ
  have h₂ := (weak_one_iff v.toH1Function g hg).mp hv φ
  have hu' : IntegrableOn (fun x => vecDot (u.grad x) (φ.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On u.gradMemL2 φ.toH1Function.gradMemL2
  have hv' : IntegrableOn (fun x => vecDot (v.grad x) (φ.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On v.gradMemL2 φ.toH1Function.gradMemL2
  have hf' : IntegrableOn (fun x => f x * φ.toFun x) U :=
    integrableOn_mul_of_memL2On hf φ.toH1Function.memL2
  have hg' : IntegrableOn (fun x => g x * φ.toFun x) U :=
    integrableOn_mul_of_memL2On hg φ.toH1Function.memL2
  have hl : (∫ x in U, vecDot (w.grad x) (φ.grad x)) =
      (∫ x in U, vecDot (u.grad x) (φ.grad x)) -
        ∫ x in U, vecDot (v.grad x) (φ.grad x) := by
    rw [← integral_sub hu' hv']
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    rw [hx]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hr : (∫ x in U, (f x - g x) * φ.toFun x) =
      (∫ x in U, f x * φ.toFun x) - ∫ x in U, g x * φ.toFun x := by
    rw [← integral_sub hf' hg']
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => sub_mul _ _ _)
  rw [hl, hr, h₁, h₂]

/-- Two `H¹₀` functions with the same Dirichlet pairings against all `H¹₀` tests
have the same gradient almost everywhere. -/
theorem h10_grad_ae_eq_of_forall_integral_eq {U : Set (Vec d)} (hU : IsOpen U)
    (u v : H10Function U)
    (h : ∀ φ : H10Function U, (∫ x in U, vecDot (u.grad x) (φ.grad x)) =
      ∫ x in U, vecDot (v.grad x) (φ.grad x)) :
    u.grad =ᵐ[volumeOn U] v.grad := by
  let Gu := h10Gradient hU (toH10HilbertGraph hU u)
  let Gv := h10Gradient hU (toH10HilbertGraph hU v)
  have hpair (w φ : H10Function U) : (∫ x in U, vecDot (w.grad x) (φ.grad x)) =
      ⟪h10Gradient hU (toH10HilbertGraph hU w),
        h10Gradient hU (toH10HilbertGraph hU φ)⟫_ℝ := by
    rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph]
    exact w.toH1Function.setIntegral_vecDot_grad_eq_inner φ.toH1Function
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hU
    (toH10HilbertGraph hU u - toH10HilbertGraph hU v)
  have h0 : ⟪Gu - Gv, Gu - Gv⟫_ℝ = 0 := by
    have hGw : h10Gradient hU (toH10HilbertGraph hU w) = Gu - Gv := by
      rw [hw, map_sub]
    have h' := h w
    rw [hpair u w, hpair v w, hGw] at h'
    rw [inner_sub_left]
    exact sub_eq_zero.mpr h'
  have heq : Gu = Gv := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp h0)
  dsimp only [Gu, Gv] at heq
  rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph] at heq
  filter_upwards [u.gradMemL2.coeFn_toHilbertVectorLp,
    v.gradMemL2.coeFn_toHilbertVectorLp] with x h₁ h₂
  rw [heq, h₂] at h₁
  exact (congrArg HilbertVec.toVec h₁).symm

/-- The gradient of an `H¹₀` solution of `-Δ w = f` is determined by `f`. -/
theorem h10_poisson_grad_ae_eq {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : MemL2On U f) (u v : H10Function U)
    (hu : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U u.toH1Function f 0)
    (hv : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) U v.toH1Function f 0) :
    u.grad =ᵐ[volumeOn U] v.grad :=
  h10_grad_ae_eq_of_forall_integral_eq hU u v fun φ =>
    ((weak_one_iff u.toH1Function f hf).mp hu φ).trans
      ((weak_one_iff v.toH1Function f hf).mp hv φ).symm

/-- The Dirichlet problem `-Δ w = f` on a ball has an `H¹₀` solution for every
`f ∈ L²`. -/
theorem exists_ball_poisson_h10 (hd : 3 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R)
    {f : Vec d → ℝ} (hf : MemL2On (euclideanBall c R) f) :
    ∃ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function f 0 := by
  let U := euclideanBall c R
  have hU : IsOpen U := isOpen_euclideanBall _ _
  have hUB : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR)
  have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have ha : IsBoundedCoercive (fun _ => (1 : Mat d)) U 1 1 := by
    refine ⟨fun i j => aestronglyMeasurable_const, zero_le_one,
      Filter.Eventually.of_forall fun x ξ => ?_,
      Filter.Eventually.of_forall fun x ξ => ?_⟩
    · rw [hone, one_mul]
    · rw [hone, one_mul]
      exact le_of_eq rfl
  have hc := isCoercive_principalForm hd hU hUB one_pos ha
  let F : Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
    (innerSL ℝ (hf.toLp f)).comp (h10Value hU)
  let E := hc.continuousLinearEquivOfBilin
  let v := E.symm ((InnerProductSpace.toDual ℝ (Rellich.H10HilbertGraph hU)).symm F)
  have hv (z : Rellich.H10HilbertGraph hU) : principalForm hU ha v z = F z := by
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪E (E.symm _), z⟫_ℝ = _
    rw [E.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hU v
  refine ⟨w, (weak_one_iff w.toH1Function f hf).mpr fun φ => ?_⟩
  have h := hv (toH10HilbertGraph hU φ)
  have hl : principalForm hU ha v (toH10HilbertGraph hU φ) =
      ∫ x in U, vecDot (w.grad x) (φ.grad x) := by
    rw [← hw]
    change principalIntoDual hU ha (h10Gradient hU (toH10HilbertGraph hU w))
      (toH10HilbertGraph hU φ) = _
    rw [h10Gradient_toH10HilbertGraph, principalIntoDual_apply hU ha w.gradMemL2 φ]
    simp only [hone]
  have hr : F (toH10HilbertGraph hU φ) = ∫ x in U, f x * φ.toFun x := by
    change ⟪hf.toLp f, h10Value hU (toH10HilbertGraph hU φ)⟫_ℝ = _
    rw [h10Value_toH10HilbertGraph, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, φ.toH1Function.memL2.coeFn_toLp] with x h₁ h₂
    rw [Real.inner_apply, h₁, h₂]
  rwa [hl, hr] at h

/-- The energy estimate `‖∇w‖₂ ≤ C(d,R) ‖f‖₂` on a fixed ball. -/
theorem exists_ball_poisson_energy_le (hd : 3 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vec d → ℝ}, MemL2On (euclideanBall c R) f →
      ∀ (w : H10Function (euclideanBall c R)),
        IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
          w.toH1Function f 0 →
        ∀ i : Fin d, eLpNorm (fun x => w.grad x i) 2 (volumeOn (euclideanBall c R)) ≤
          C * eLpNorm f 2 (volumeOn (euclideanBall c R)) := by
  obtain ⟨CE, hCE, henergy⟩ :=
    NewtonGreen.eLpNorm_poisson_grad_le_sobolev_dual (d := d) hd
  let U := euclideanBall c R
  let μ := volumeOn U
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume U from Measure.restrict_apply_univ U]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let s : ℝ := (2 * (d : ℝ)) / ((d : ℝ) + 2)
  have hs0 : 0 < s := by
    change 0 < (2 * (d : ℝ)) / ((d : ℝ) + 2)
    positivity
  have hs2 : ENNReal.ofReal s ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    change (2 * (d : ℝ)) / ((d : ℝ) + 2) ≤ 2
    rw [div_le_iff₀ (by positivity)]
    linarith
  let K : ℝ≥0∞ := μ univ ^ (1 / (ENNReal.ofReal s).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hK : K ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofNat, sub_nonneg]
    refine one_div_le_one_div_of_le hs0 ?_
    have h := ENNReal.toReal_mono ENNReal.ofNat_ne_top hs2
    rwa [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofNat] at h
  refine ⟨ENNReal.ofReal CE * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,
    fun {f} hf w hw i => ?_⟩
  have hfs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs2 hf.aestronglyMeasurable
  have hfm : MemLp f (ENNReal.ofReal s) μ :=
    hfs.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hK.lt_top)
  have h := henergy c hR hfm w hw
  have hm : MemLp (fun x => vecEuclideanNorm (w.grad x)) 2 μ := by
    have h' := (gradMemLpOn_iff_memLp_toHilbertVecField.mp w.gradMemL2).norm
    refine h'.congr_norm (h'.aestronglyMeasurable.congr (Filter.Eventually.of_forall
      fun x => ?_)) (Filter.Eventually.of_forall fun x => ?_)
    · exact norm_toHilbertVecField_apply _ x
    · rw [norm_toHilbertVecField_apply]
  calc eLpNorm (fun x => w.grad x i) 2 μ
      ≤ eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 μ := by
        refine eLpNorm_mono_real (w.gradMemL2 i).aestronglyMeasurable fun x => ?_
        rw [Real.norm_eq_abs]
        exact abs_apply_le_vecEuclideanNorm _ i
    _ = ENNReal.ofReal (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 μ).toReal :=
        (ENNReal.ofReal_toReal hm.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal (CE * (eLpNorm f (ENNReal.ofReal s) μ).toReal) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal CE * eLpNorm f (ENNReal.ofReal s) μ := by
        rw [ENNReal.ofReal_mul hCE, ENNReal.ofReal_toReal hfm.eLpNorm_ne_top]
    _ ≤ ENNReal.ofReal CE * (eLpNorm f 2 μ * K) := mul_le_mul_right hfs _
    _ = ENNReal.ofReal CE * K * eLpNorm f 2 μ := by ring

end IsotropicDrift.Foundations.NewtonForms
