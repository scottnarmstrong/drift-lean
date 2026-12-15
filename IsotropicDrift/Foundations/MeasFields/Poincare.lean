/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Principal
import PDEFoundation.Sobolev.Inequalities.ZeroBoundaryPoincare
import PDEFoundation.Geometry.AxisBox

/-!
# Zero boundary Poincaré on a bounded open set in every positive dimension

Coercivity of the principal form of a bounded coercive coefficient on `H¹₀(B₀)`, `B₀` bounded
open, `d ≥ 1`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift
open scoped RoughDrift

variable {d : ℕ} {B0 : Set (PDE.Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Poincaré on a bounded open set, in every positive dimension -/

private theorem eLpNorm_two_le_of_integral_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∫ x, f x ^ 2 ∂μ ≤ L ^ 2 * ∫ x, g x ^ 2 ∂μ) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal L * eLpNorm g 2 μ := by
  have hsq : ∀ φ : α → ℝ, MemLp φ 2 μ →
      eLpNorm φ 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, φ x ^ 2 ∂μ)) := by
    intro φ hφ
    rw [hφ.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    congr 1
    rw [Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖φ x‖ ^ (2 : ℝ) = φ x ^ 2
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsq f hf, hsq g hg, ← ENNReal.ofReal_mul hL]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt (L ^ 2 * ∫ x, g x ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt h
    _ = L * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

/-- Zero boundary Poincaré for the representative of an `H¹₀` function on a bounded open set. -/
private theorem exists_eLpNorm_h10_le_grad (hd : 0 < d) (hB0b : Bornology.IsBounded B0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : H10Function B0,
      eLpNorm v.toH1Function.toFun 2 (volume.restrict B0) ≤
        ENNReal.ofReal L * eLpNorm (fun x => v.toH1Function.grad x ⟨0, hd⟩) 2
          (volume.restrict B0) := by
  obtain ⟨R, hR, hsub⟩ := hB0b.subset_ball_lt 0 (0 : PDE.Vec d)
  set a : PDE.Vec d := fun _ => -R with ha
  set b : PDE.Vec d := fun _ => R with hb
  have hbox : B0 ⊆ axisBox a b := by
    intro x hx i _
    have h := hsub hx
    rw [mem_ball_zero_iff] at h
    have hi : |x i| < R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans_lt h
    exact abs_lt.1 hi
  refine ⟨2 * R, by positivity, fun v => ?_⟩
  set i0 : Fin d := ⟨0, hd⟩
  set f : ℕ → PDE.Vec d → ℝ := v.approx with hf
  set g : ℕ → PDE.Vec d → ℝ := fun n x => (fderiv ℝ (v.approx n) x) (basisVec i0) with hg
  have hfm : ∀ n, MemLp (f n) 2 (volume.restrict B0) := fun n =>
    (v.approx_smooth n).continuous.memLp_of_hasCompactSupport (v.approx_hasCompactSupport n)
  have hgm : ∀ n, MemLp (g n) 2 (volume.restrict B0) := fun n =>
    (((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      ((v.approx_hasCompactSupport n).fderiv_apply ℝ (basisVec i0))
  have hsmooth : ∀ n, eLpNorm (f n) 2 (volume.restrict B0) ≤
      ENNReal.ofReal (2 * R) * eLpNorm (g n) 2 (volume.restrict B0) := by
    intro n
    refine eLpNorm_two_le_of_integral_sq_le (hfm n) (hgm n) (by positivity) ?_
    have h := setIntegral_sq_le_side_sq_setIntegral_sq_fderiv_coord_of_tsupport_subset_axisBox
      (a := a) (b := b) (v.approx_smooth n) (v.approx_hasCompactSupport n)
      ((v.approx_support_subset n).trans hbox) (fun _ => by
        simp only [ha, hb]
        linarith only [hR]) i0
    have hside : b i0 - a i0 = 2 * R := by
      simp only [ha, hb]
      ring
    have hloc : ∀ φ : PDE.Vec d → ℝ, (∀ x, x ∉ tsupport (v.approx n) → φ x = 0) →
        ∫ x in axisBox a b, φ x = ∫ x in B0, φ x := by
      intro φ hφ
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          hφ x fun hm => hx (hbox (v.approx_support_subset n hm)),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          hφ x fun hm => hx (v.approx_support_subset n hm)]
    rw [hside, hloc _ (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero]),
      hloc _ (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, zero_pow two_ne_zero])] at h
    exact h
  -- pass to the limit
  have hval := v.tendsto_approx
  have hder := v.tendsto_approx_grad i0
  have hvm : MemLp v.toH1Function.toFun 2 (volume.restrict B0) := v.toH1Function.memL2
  have hwm : MemLp (fun x => v.toH1Function.grad x i0) 2 (volume.restrict B0) :=
    v.toH1Function.gradMemL2 i0
  have hbound : ∀ n, eLpNorm v.toH1Function.toFun 2 (volume.restrict B0) ≤
      ENNReal.ofReal (2 * R) *
        (eLpNorm (fun x => v.toH1Function.grad x i0) 2 (volume.restrict B0) +
          eLpNorm (fun x => g n x - v.toH1Function.grad x i0) 2 (volume.restrict B0)) +
        eLpNorm (fun x => f n x - v.toH1Function.toFun x) 2 (volume.restrict B0) := by
    intro n
    have h1 : eLpNorm v.toH1Function.toFun 2 (volume.restrict B0) ≤
        eLpNorm (f n) 2 (volume.restrict B0) +
          eLpNorm (fun x => f n x - v.toH1Function.toFun x) 2 (volume.restrict B0) := by
      have h := eLpNorm_sub_le (μ := volume.restrict B0) (p := 2) (f := f n)
        (g := fun x => f n x - v.toH1Function.toFun x) (by norm_num)
      have heq : (f n - fun x => f n x - v.toH1Function.toFun x) = v.toH1Function.toFun := by
        funext x
        simp only [Pi.sub_apply, sub_sub_cancel]
      rwa [heq] at h
    have h2 : eLpNorm (g n) 2 (volume.restrict B0) ≤
        eLpNorm (fun x => v.toH1Function.grad x i0) 2 (volume.restrict B0) +
          eLpNorm (fun x => g n x - v.toH1Function.grad x i0) 2 (volume.restrict B0) := by
      have h := eLpNorm_add_le (μ := volume.restrict B0) (p := 2)
        (f := fun x => v.toH1Function.grad x i0)
        (g := fun x => g n x - v.toH1Function.grad x i0) (by norm_num)
      have heq : ((fun x => v.toH1Function.grad x i0) +
          fun x => g n x - v.toH1Function.grad x i0) = g n := by
        funext x
        simp only [Pi.add_apply, add_sub_cancel]
      rwa [heq] at h
    exact h1.trans (add_le_add ((hsmooth n).trans (mul_le_mul_right h2 _)) le_rfl)
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * R) *
        (eLpNorm (fun x => v.toH1Function.grad x i0) 2 (volume.restrict B0) +
          eLpNorm (fun x => g n x - v.toH1Function.grad x i0) 2 (volume.restrict B0)) +
        eLpNorm (fun x => f n x - v.toH1Function.toFun x) 2 (volume.restrict B0)) atTop
      (𝓝 (ENNReal.ofReal (2 * R) *
        (eLpNorm (fun x => v.toH1Function.grad x i0) 2 (volume.restrict B0) + 0) + 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hder)
      (Or.inr ENNReal.ofReal_ne_top)).add hval
  rw [add_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- **Poincaré on the energy space** of a bounded open set, `d ≥ 1`. -/
theorem exists_norm_h10Value_le_norm_h10Gradient (hd : 0 < d) (hB0 : IsOpen B0)
    (hB0b : Bornology.IsBounded B0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Rellich.H10HilbertGraph hB0,
      ‖h10Value hB0 z‖ ≤ L * ‖h10Gradient hB0 z‖ := by
  obtain ⟨L, hL, h⟩ := exists_eLpNorm_h10_le_grad hd hB0b
  refine ⟨L, hL, fun z => ?_⟩
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hB0 z
  rw [h10Value_toH10HilbertGraph, h10Gradient_toH10HilbertGraph, Lp.norm_toLp]
  have hG : MemLp (toHilbertVecField v.toH1Function.grad) 2 (volume.restrict B0) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp v.toH1Function.gradMemL2
  have hnorm : ‖v.toH1Function.gradMemL2.toHilbertVectorLp‖ =
      (eLpNorm (toHilbertVecField v.toH1Function.grad) 2 (volume.restrict B0)).toReal :=
    Lp.norm_toLp _ hG
  have hcomp : eLpNorm (fun x => v.toH1Function.grad x ⟨0, hd⟩) 2 (volume.restrict B0) ≤
      eLpNorm (toHilbertVecField v.toH1Function.grad) 2 (volume.restrict B0) := by
    refine eLpNorm_mono (v.toH1Function.gradMemL2 ⟨0, hd⟩).aestronglyMeasurable fun x => ?_
    exact PiLp.norm_apply_le (toHilbertVecField v.toH1Function.grad x) ⟨0, hd⟩
  rw [hnorm]
  have hfin : ENNReal.ofReal L *
      eLpNorm (toHilbertVecField v.toH1Function.grad) 2 (volume.restrict B0) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have := ENNReal.toReal_mono hfin ((h v).trans (mul_le_mul_right hcomp _))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at this

/-- The principal form of a bounded coercive coefficient is coercive on the energy space of a
bounded open set, `d ≥ 1`. -/
theorem exists_principalForm_coercive (hd : 0 < d) (hB0 : IsOpen B0)
    (hB0b : Bornology.IsBounded B0) {a : PDE.Vec d → PDE.Mat d} {κ M : ℝ} (hκ : 0 < κ)
    (ha : IsBoundedCoercive a B0 κ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Rellich.H10HilbertGraph hB0,
      c * ‖z‖ ^ 2 ≤ principalForm hB0 ha z z := by
  obtain ⟨L, -, hL⟩ := exists_norm_h10Value_le_norm_h10Gradient hd hB0 hB0b
  have hC : (0 : ℝ) < L ^ 2 + 1 := by positivity
  refine ⟨κ / (L ^ 2 + 1), div_pos hκ hC, fun z => ?_⟩
  have h1 : ‖z‖ ^ 2 ≤ (L ^ 2 + 1) * ‖h10Gradient hB0 z‖ ^ 2 := by
    rw [norm_sq_h10HilbertGraph, add_mul, one_mul, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hL z) 2) le_rfl
  calc κ / (L ^ 2 + 1) * ‖z‖ ^ 2
      ≤ κ / (L ^ 2 + 1) * ((L ^ 2 + 1) * ‖h10Gradient hB0 z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (div_pos hκ hC).le
    _ = κ * ‖h10Gradient hB0 z‖ ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
    _ ≤ _ := mul_norm_gradient_sq_le_principalForm hB0 ha z

end IsotropicDrift.Foundations.MeasFields
