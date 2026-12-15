/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.NegativeDuality
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import PDEFoundation.Sobolev.W1p.ConvexApprox.Density
import PDEFoundation.Euler.L2Limit
import IsotropicDrift.Foundations.Extension.CubeAverages
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Dual testing by an (H^1) source times a zero-trace solution

The product and dual estimate are those in
Section 15.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Strips

private theorem tendsto_product_zero {X : Type*} [MeasurableSpace X] {m : Measure X}
    {F G : ℕ → X → ℝ}
    (hF : Tendsto (fun n => eLpNorm (F n) 2 m) atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm (G n) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n * G n) 1 m) atTop (𝓝 0) := by
  have hp := ENNReal.Tendsto.mul hF (Or.inr ENNReal.zero_ne_top)
    hG (Or.inr ENNReal.zero_ne_top)
  rw [mul_zero] at hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1)
    (φ := F n) (f := G n) zero_lt_one

private theorem tendsto_product_L1 {X : Type*} [MeasurableSpace X] {m : Measure X}
    {a b : X → ℝ} (ha : MemLp a 2 m) (hb : MemLp b 2 m)
    {A B : ℕ → X → ℝ}
    (hA : Tendsto (fun n => eLpNorm (A n - a) 2 m) atTop (𝓝 0))
    (hB : Tendsto (fun n => eLpNorm (B n - b) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (A n * B n - a * b) 1 m) atTop (𝓝 0) := by
  have h1 := SobolevAdapt.tendsto_eLpNorm_mul_zero (r := 1) zero_lt_one ha hB
  have h2 := SobolevAdapt.tendsto_eLpNorm_mul_zero (r := 1) zero_lt_one hb hA
  have hp' := tendsto_product_zero hA hB
  have hlim := (hp'.add h1).add h2
  simp only [add_zero] at hlim
  apply tendsto_const_nhds.squeeze hlim (fun _ => bot_le)
  intro n
  have heq : A n * B n - a * b =
      (A n - a) * (B n - b) + (fun x => a x * (B n - b) x) +
        (fun x => b x * (A n - a) x) := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  change eLpNorm (A n * B n - a * b) 1 m ≤ _
  rw [heq]
  exact (eLpNorm_add_le (p := 1) le_rfl).trans
    (add_le_add (eLpNorm_add_le (p := 1) le_rfl) le_rfl)

/-- The product (fz) is in the zero-trace (W^{1,1}) test class, with
the prescribed weak gradient. Source Section 15. -/
theorem exists_cube_w11_zeroTrace_product {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (f : H1Function (cube c R)) (z : H10Function (cube c R)) :
    ∃ φ : W1pFunction (cube c R) 1, φ.HasSupportedSmoothApproximation ∧
      φ.toFun = (fun x => f.toFun x * z.toFun x) ∧
      φ.grad = (fun x i => f.toFun x * z.grad x i + z.toFun x * f.grad x i) := by
  let U := cube c R
  have hU := PoincareForms.isOpenBoundedConvexDomain_cube c R
  let φ : W1pFunction U 1 :=
    ⟨fun x => f.toFun x * z.toFun x,
      fun x i => f.toFun x * z.grad x i + z.toFun x * f.grad x i,
      f.memL2.fun_mul z.toH1Function.memL2,
      fun i => (f.memL2.fun_mul (z.gradMemL2 i)).add
        (z.toH1Function.memL2.fun_mul (f.gradMemL2 i)),
      SobolevAdapt.hasWeakGradientOn_mul hU.isOpen f z.toH1Function⟩
  refine ⟨φ, ?_, rfl, rfl⟩
  have hr : 0 < R / 4 := by positivity
  have hball : Metric.closedBall c (R / 4) ⊆ U := by
    rw [show U = cube c R from rfl, PoincareForms.cube_eq_metric_ball c hR]
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hR]))
  let a (n : ℕ) := W1pFunction.convexApproxSmoothW1p hU
    (by norm_num) f.toW1pFunction c hr n
  have ha (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n).toFun :=
    W1pFunction.contDiff_convexApproxSmoothW1p_toFun hU
      (by norm_num) f.toW1pFunction c hr n
  have hav := W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub
    hU (by norm_num) (by norm_num) f.toW1pFunction hball hr
  have hag := W1pFunction.tendsto_convexApproxSmoothW1p_grad_coord_eLpNorm_sub
    hU (by norm_num) (by norm_num) f.toW1pFunction hball hr
  refine ⟨{
    approx := fun n x => (a n).toFun x * z.approx n x
    approx_smooth := fun n => (ha n).mul (z.approx_smooth n)
    approx_hasCompactSupport := fun n => (z.approx_hasCompactSupport n).mul_left
    approx_tsupport_subset := fun n => tsupport_mul_subset_right.trans (z.approx_support_subset n)
    tendsto_value := ?_
    tendsto_grad := ?_ }⟩
  · exact tendsto_product_L1 f.memL2 z.toH1Function.memL2 hav z.tendsto_approx
  · intro i
    have h1 := tendsto_product_L1 f.memL2 (z.gradMemL2 i) hav (z.tendsto_approx_grad i)
    have h2 := tendsto_product_L1 z.toH1Function.memL2 (f.gradMemL2 i) z.tendsto_approx (hag i)
    have hlim := h1.add h2
    simp only [add_zero] at hlim
    apply tendsto_const_nhds.squeeze hlim (fun _ => bot_le)
    intro n
    have heq : (fun x =>
        (fderiv ℝ (fun y => (a n).toFun y * z.approx n y) x) (basisVec i) - φ.grad x i) =
      ((a n).toFun * (fun x => fderiv ℝ (z.approx n) x (basisVec i)) -
        f.toFun * (fun x => z.grad x i)) +
      (z.approx n * (fun x => (a n).grad x i) -
        z.toFun * (fun x => f.grad x i)) := by
      funext x
      change fderiv ℝ ((a n).toFun * z.approx n) x (basisVec i) - φ.grad x i = _
      rw [fderiv_mul ((ha n).differentiable (by simp) x)
        ((z.approx_smooth n).differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.sub_apply, Pi.mul_apply]
      change (a n).toFun x * fderiv ℝ (z.approx n) x (basisVec i) +
        z.approx n x * (a n).grad x i -
        (f.toFun x * z.grad x i + z.toFun x * f.grad x i) = _
      ring
    change eLpNorm (fun x =>
      fderiv ℝ (fun y => (a n).toFun y * z.approx n y) x (basisVec i) - φ.grad x i)
        1 (volumeOn U) ≤ _
    rw [heq]
    exact eLpNorm_add_le le_rfl

private theorem abs_mul_gradient_integral_le {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} {G : Vec d → Vec d}
    (hf : MemL2On U f) (hG : ∀ i, MemL2On U (fun x => G x i)) :
    (∫ x in U, |f x| * vecEuclideanNorm (G x)) ≤
      Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (G x)) := by
  have hG' := GradMemLpOn.memLp_vecEuclideanNorm (p := 2) (Du := G) hG
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_eLpNorm_two hf.norm hG')
  rw [eLpNorm_norm _ hf.aestronglyMeasurable] at hcs
  simp_rw [← vecEuclideanNorm_sq]
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, ← toReal_eLpNorm_two_sq_eq_integral_sq hG',
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg]
  simpa only [Real.norm_eq_abs] using hcs

/-- The negative norm applied to the actual product, with ordinary
Lebesgue norms on the right. The paper, Section 15. -/
theorem abs_integral_source_mul_le_of_negNorm_le {d : ℕ} (c : Vec d)
    {R μ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) :
    let U := cube c R
    ∀ (w : Vec d → ℝ), MemLp w ∞ (volumeOn U) →
      ENNReal.ofReal R⁻¹ * negNorm U w ≤ ENNReal.ofReal μ →
      ∀ (f : H1Function U) (z : H10Function U),
      |∫ x in U, w x * (f.toFun x * z.toFun x)| ≤
        R * μ * (Real.sqrt (∫ x in U, f.toFun x ^ 2) *
            Real.sqrt (∫ x in U, vecNormSq (z.grad x)) +
          Real.sqrt (∫ x in U, vecNormSq (f.grad x)) *
            Real.sqrt (∫ x in U, z.toFun x ^ 2)) := by
  intro U w hw hn f z
  obtain ⟨φ, hφ, hval, hgrad⟩ := exists_cube_w11_zeroTrace_product c hR f z
  have hBound := mul_le_mul' (le_refl (ENNReal.ofReal R)) hn
  rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one,
    one_mul, ← ENNReal.ofReal_mul hR.le] at hBound
  have hint : IntegrableOn (fun x => w x * φ x) U :=
    memLp_one_iff_integrable.mp (hw.fun_mul φ.memLp)
  have h := abs_average_mul_le_of_negNorm_le (mul_nonneg hR.le hμ) hBound φ hφ hint
  have hg := memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
  have htop := (PoincareForms.volume_cube_lt_top c hR).ne
  have hpos := ENNReal.toReal_pos (PoincareForms.volume_cube_pos c hR).ne' htop
  rw [setAverage_eq, smul_eq_mul, measureReal_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    PoincareForms.avgLpNorm_eq_mul_eLpNorm 1 htop] at h
  simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one, ENNReal.toReal_mul, ENNReal.toReal_inv] at h
  rw [← Extension.ofReal_integral_abs_eq_eLpNorm_one hg,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at h
  simp only [abs_of_nonneg (vecEuclideanNorm_nonneg _)] at h
  rw [mul_left_comm (R * μ), hval] at h
  refine (le_of_mul_le_mul_left h (inv_pos.mpr hpos)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hR.le hμ)
  have hfG := f.toW1pFunction.gradMemLp.memLp_vecEuclideanNorm
  have hzG := z.toH1Function.toW1pFunction.gradMemLp.memLp_vecEuclideanNorm
  have h1 : IntegrableOn (fun x => |f.toFun x| * vecEuclideanNorm (z.grad x)) U :=
    memLp_one_iff_integrable.mp (f.memL2.norm.fun_mul hzG)
  have h2 : IntegrableOn (fun x => |z.toFun x| * vecEuclideanNorm (f.grad x)) U :=
    memLp_one_iff_integrable.mp (z.toH1Function.memL2.norm.fun_mul hfG)
  calc
    _ ≤ ∫ x in U, (|f.toFun x| * vecEuclideanNorm (z.grad x) +
        |z.toFun x| * vecEuclideanNorm (f.grad x)) := by
      refine integral_mono hg (h1.add h2) fun x => ?_
      rw [hgrad]
      change vecEuclideanNorm (f.toFun x • z.grad x + z.toFun x • f.grad x) ≤ _
      exact (vecEuclideanNorm_add_le _ _).trans_eq (by rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul])
    _ ≤ _ := by
      rw [integral_add h1 h2, mul_comm (Real.sqrt (∫ x in U, vecNormSq (f.grad x)))]
      exact add_le_add (abs_mul_gradient_integral_le f.memL2 z.gradMemL2)
        (abs_mul_gradient_integral_le z.toH1Function.memL2 f.gradMemL2)

end IsotropicDrift.Foundations.Strips
