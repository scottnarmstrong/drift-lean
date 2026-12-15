/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenLoad

/-! # Quadratic Newtonian forms on bounded supports

Section 16 of an earlier version. The absolute integral is controlled by
the row mass times the square of the load. This is also the domination
needed for approximation by bounded loads.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology

noncomputable section

variable {d : ℕ}

/-- Scalar kernel quadratic form over a source region. -/
def kernelForm (A : Set (Vec d)) (K : Vec d × Vec d → ℝ) (f : Vec d → ℝ) : ℝ :=
  ∫ x in A, ∫ y in A, K (x, y) * f x * f y

private theorem integrable_abs_kernel_mul_right {A : Set (Vec d)} (hA : MeasurableSet A)
    {K : Vec d × Vec d → ℝ} (hK : Measurable K)
    {M : ℝ} (hcol : ∀ y ∈ A, IntegrableOn (fun x => K (x, y)) A ∧
      (∫ x in A, |K (x, y)|) ≤ M)
    {F : Vec d → ℝ} (hF : IntegrableOn F A) :
    Integrable (fun z : Vec d × Vec d => |K z| * F z.2)
      ((volume.restrict A).prod (volume.restrict A)) := by
  let μ := volume.restrict A
  let D : Vec d × Vec d → ℝ := fun z => |K z| * F z.2
  have hm : AEStronglyMeasurable D (μ.prod μ) :=
    (show AEStronglyMeasurable (fun z => |K z|) (μ.prod μ) from
      (continuous_abs.measurable.comp hK).aestronglyMeasurable).mul
      hF.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hA] with y hy
    exact (hcol y hy).1.abs.mul_const (F y)
  · apply (hF.abs.const_mul M).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [ae_restrict_mem hA] with y hy
    change ‖∫ x, ‖D (x, y)‖ ∂μ‖ ≤ M * |F y|
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [D, Real.norm_eq_abs, abs_mul, abs_abs]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol y hy).2 (abs_nonneg _)

private theorem kernel_square_majorant {A : Set (Vec d)} (hA : MeasurableSet A)
    {K : Vec d × Vec d → ℝ} (hK : Measurable K) (hsym : ∀ x y, K (x, y) = K (y, x))
    {M : ℝ} (hcol : ∀ y ∈ A, IntegrableOn (fun x => K (x, y)) A ∧
      (∫ x in A, |K (x, y)|) ≤ M)
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    Integrable (fun z : Vec d × Vec d => |K z| * (f z.1 ^ 2 + f z.2 ^ 2) / 2)
      ((volume.restrict A).prod (volume.restrict A)) := by
  have h₂ := integrable_abs_kernel_mul_right hA hK hcol hf.integrable_sq
  have h₁ := h₂.swap
  have hswap : (fun z : Vec d × Vec d => |K z.swap| * f z.1 ^ 2) =
      fun z => |K z| * f z.1 ^ 2 := by
    funext z
    exact congrArg (fun t => |t| * f z.1 ^ 2) (hsym z.2 z.1)
  change Integrable (fun z : Vec d × Vec d => |K z.swap| * f z.1 ^ 2) _ at h₁
  rw [hswap] at h₁
  have ha := (h₁.add h₂).div_const 2
  simpa only [Pi.add_apply, mul_add] using ha

private theorem kernel_mul_le_majorant {K : Vec d × Vec d → ℝ} {u f : Vec d → ℝ}
    (huf : ∀ x, |u x| ≤ |f x|) (z : Vec d × Vec d) :
    ‖K z * u z.1 * u z.2‖ ≤ |K z| * (f z.1 ^ 2 + f z.2 ^ 2) / 2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul (huf _) (huf _) (abs_nonneg _) (abs_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (|f z.1| - |f z.2|), sq_abs (f z.1), sq_abs (f z.2)]

/-- A symmetric kernel with uniformly integrable columns defines an absolutely
convergent quadratic form on an L² load. -/
theorem integrable_kernelForm {A : Set (Vec d)} (hA : MeasurableSet A)
    {K : Vec d × Vec d → ℝ} (hK : Measurable K) (hsym : ∀ x y, K (x, y) = K (y, x))
    {M : ℝ} (hcol : ∀ y ∈ A, IntegrableOn (fun x => K (x, y)) A ∧
      (∫ x in A, |K (x, y)|) ≤ M)
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    Integrable (fun z : Vec d × Vec d => K z * f z.1 * f z.2)
      ((volume.restrict A).prod (volume.restrict A)) :=
  (kernel_square_majorant hA hK hsym hcol hf).mono'
    ((hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
      hf.aestronglyMeasurable.comp_snd)
    (Eventually.of_forall (kernel_mul_le_majorant fun _ => le_rfl))

/-- The kernel quadratic form is continuous under dominated pointwise
approximation of an L² load. -/
theorem tendsto_kernelForm_of_dominated {A : Set (Vec d)} (hA : MeasurableSet A)
    {K : Vec d × Vec d → ℝ} (hK : Measurable K) (hsym : ∀ x y, K (x, y) = K (y, x))
    {M : ℝ} (hcol : ∀ y ∈ A, IntegrableOn (fun x => K (x, y)) A ∧
      (∫ x in A, |K (x, y)|) ≤ M)
    {f : Vec d → ℝ} (hf : MemL2On A f) {u : ℕ → Vec d → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) (volume.restrict A))
    (huf : ∀ n x, |u n x| ≤ |f x|)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => kernelForm A K (u n)) atTop (𝓝 (kernelForm A K f)) := by
  let μ := volume.restrict A
  have hi (n : ℕ) : MemL2On A (u n) :=
    hf.norm.mono' (hu n) (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using huf n x)
  have h₁ (n : ℕ) := integrable_kernelForm hA hK hsym hcol (hi n)
  have h₂ := integrable_kernelForm hA hK hsym hcol hf
  have ht : Tendsto (fun n => ∫ z : Vec d × Vec d, K z * u n z.1 * u n z.2 ∂μ.prod μ)
      atTop (𝓝 (∫ z : Vec d × Vec d, K z * f z.1 * f z.2 ∂μ.prod μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun z : Vec d × Vec d => |K z| * (f z.1 ^ 2 + f z.2 ^ 2) / 2)
      (fun n => (h₁ n).aestronglyMeasurable)
      (kernel_square_majorant hA hK hsym hcol hf)
      (fun n => Eventually.of_forall (kernel_mul_le_majorant (huf n)))
      (Eventually.of_forall fun z => (tendsto_const_nhds.mul (hlim z.1)).mul (hlim z.2))
  rw [integral_prod _ h₂] at ht
  exact ht.congr fun n => integral_prod _ (h₁ n)

/-- The Newtonian kernel has a uniform column mass on any region of finite volume. -/
theorem fundamental_column_mass (hd : 3 ≤ d) {A : Set (Vec d)} (hA : volume A ≠ ⊤) :
    ∃ M : ℝ, ∀ y ∈ A, IntegrableOn (fun x => fundamental (x - y)) A ∧
      (∫ x in A, |fundamental (x - y)|) ≤ M := by
  refine ⟨1 / (2 * ((d : ℝ) - 2)) + (newtonConst d / ((d : ℝ) - 2)) * (volume A).toReal,
    fun y _ => ?_⟩
  simpa only [abs_of_nonneg (fundamental_nonneg hd _), one_pow, Real.one_rpow, mul_one] using
    integral_fundamental_set_le hd y hA one_pos

end

end IsotropicDrift.Foundations.NewtonGreen
