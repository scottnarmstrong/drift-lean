/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelPairing
import Mathlib.MeasureTheory.Function.Holder

/-!
# Transfer of the local strong estimate to the transposed operator

The (L^q) bound of a bounded truncation implies the (L^p) bound for its
transpose when (p) and (q) are conjugate and (p ge 2). The argument
tests against the pointwise norming function on the observation set.

This is used for the estimate of the cancelled affine kernel.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- A conjugate-exponent estimate for the transpose gives the strong
estimate for the original bounded kernel. -/
theorem eLpNorm_kernelIntegral_le_of_transpose {d : ℕ}
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {U V : Set (Vec d)} (_hU : MeasurableSet U) (hV : MeasurableSet V)
    (hVfin : volume V < ⊤)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (C : ℝ≥0∞)
    (hT : ∀ {g : Vec d → ℝ}, Measurable g → Integrable g → (∀ x ∉ V, g x = 0) →
      MemLp g (ENNReal.ofReal q) volume →
      eLpNorm (kernelIntegral (fun y x => K x y) g) (ENNReal.ofReal q) (volume.restrict U)
        ≤ C * eLpNorm g (ENNReal.ofReal q) volume)
    {f : Vec d → ℝ} (hf : Integrable f) (hfU : ∀ x ∉ U, f x = 0)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kernelIntegral K f) (ENNReal.ofReal p) (volume.restrict V) ≤
      C * eLpNorm f (ENNReal.ofReal p) volume := by
  let μ := (volume : Measure (Vec d)).restrict V
  let ν := (volume : Measure (Vec d)).restrict U
  let G := kernelIntegral K f
  let g := V.indicator (fun x => |G x| ^ (p - 2) * G x)
  let N := eLpNorm G (ENNReal.ofReal p) μ
  have hN : N < ⊤ := memLp_kernelIntegral_restrict hK hB hf hVfin _
  by_cases hN0 : N = 0
  · change N ≤ _
    simp only [hN0, zero_le]
  have hgM : Measurable g :=
    (((continuous_abs.measurable.comp (measurable_kernelIntegral_of_integrable hK hf)).pow_const _).mul
      (measurable_kernelIntegral_of_integrable hK hf)).indicator hV
  have hGm : Measurable G := measurable_kernelIntegral_of_integrable hK hf
  have hg0 : ∀ x ∉ V, g x = 0 := fun _ hx => indicator_of_notMem hx _
  have hgS : Function.support g ⊆ V := fun x hx => by
    by_contra hn
    exact hx (hg0 x hn)
  have he (x : Vec d) (hx : x ∈ V) : ‖g x‖ = ‖G x‖ ^ (p - 1) := by
    dsimp only [g]
    rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_eq_abs]
    calc
      _ = |G x| ^ (p - 2) * |G x| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hp) zero_le_one,
          show p - 2 + 1 = p - 1 by ring]
  have hgnorm : eLpNorm g (ENNReal.ofReal q) volume = N ^ (p - 1) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hgM.aestronglyMeasurable hgS]
    have h₀ : AEStronglyMeasurable (fun x => ‖G x‖ ^ (p - 1)) μ :=
      (hGm.norm.pow_const _).aestronglyMeasurable
    rw [eLpNorm_congr_norm_ae hgM.aestronglyMeasurable h₀ (by
      filter_upwards [ae_restrict_mem hV] with x hx
      rw [he x hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])]
    rw [eLpNorm_norm_rpow _ hGm.aestronglyMeasurable hpq.sub_one_pos,
      ← ENNReal.ofReal_mul hpq.symm.nonneg, mul_comm q, hpq.sub_one_mul_conj]
  have hgq : MemLp g (ENNReal.ofReal q) volume := by
    rw [memLp_iff, hgnorm]
    exact ENNReal.rpow_lt_top_of_nonneg hpq.sub_one_pos.le hN.ne
  have hgi : Integrable g := memLp_one_iff_integrable.1
    (hgq.mono_exponent_of_measure_support_ne_top hg0 hVfin.ne
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le))
  have hProd : Integrable (fun x => G x * g x) μ := by
    let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
    have hpG : MemLp G (ENNReal.ofReal p) μ := hN
    exact MemLp.integrable_mul hpG (hgq.restrict V)
  have hP (x : Vec d) (hx : x ∈ V) : G x * g x = ‖G x‖ ^ p := by
    dsimp only [g]
    rw [indicator_of_mem hx, Real.norm_eq_abs]
    calc
      _ = |G x| ^ (p - 2) * |G x| ^ (2 : ℕ) := by rw [sq_abs]; ring
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hp)
          (by norm_num), sub_add_cancel]
  have hI : ‖∫ x, G x * g x‖ₑ = N ^ p := by
    have hset : (∫ x, G x * g x) = ∫ x, G x * g x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        change G x * g x = 0
        rw [hg0 x hx, mul_zero])).symm
    have hn : 0 ≤ᵐ[μ] fun x => G x * g x := by
      filter_upwards [ae_restrict_mem hV] with x hx
      change 0 ≤ G x * g x
      rw [hP x hx]
      exact Real.rpow_nonneg (norm_nonneg _) _
    rw [hset, Real.enorm_eq_ofReal (integral_nonneg_of_ae hn),
      ofReal_integral_eq_lintegral_ofReal hProd hn]
    have hnormp : eLpNorm (fun x => ‖G x‖ ^ p) 1 μ = N ^ p := by
      rw [eLpNorm_norm_rpow G hGm.aestronglyMeasurable hpq.pos (p := 1), one_mul]
    rw [← hnormp, eLpNorm_one_eq_lintegral_enorm (hGm.norm.pow_const _).aestronglyMeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hV] with x hx
    change ENNReal.ofReal (G x * g x) = ‖‖G x‖ ^ p‖ₑ
    rw [hP x hx, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  let H := kernelIntegral (fun y x => K x y) g
  have hKt : Measurable (Function.uncurry (fun y x => K x y)) :=
    hK.comp measurable_swap
  have hHm : Measurable H := measurable_kernelIntegral_of_integrable hKt hgi
  have hpair : (∫ x, G x * g x) = ∫ x, f x * H x ∂ν := by
    rw [integral_kernelIntegral_mul_eq_transpose hK hB hf hgi]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      change f x * H x = 0
      rw [hfU x hx, zero_mul])).symm
  have hNorm : (∫⁻ x, ‖f x * H x‖ₑ ∂ν) ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm H (ENNReal.ofReal q) ν := by
    let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
    change (∫⁻ x, ‖(f * H) x‖ₑ ∂ν) ≤ _
    have hm : AEStronglyMeasurable (f * H) ν :=
      hfp.aestronglyMeasurable.restrict.mul hHm.aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_enorm hm]
    have hfs : Function.support f ⊆ U := fun x hx => by
      by_contra hn
      exact hx (hfU x hn)
    rw [← eLpNorm_restrict_eq_of_support_subset hfp.aestronglyMeasurable hfs]
    exact eLpNorm_smul_le_mul_eLpNorm hfp.aestronglyMeasurable.restrict hHm.aestronglyMeasurable
  have hmain : N ^ p ≤ (C * eLpNorm f (ENNReal.ofReal p) volume) * N ^ (p - 1) := by
    rw [← hI, hpair]
    refine (enorm_integral_le_lintegral_enorm _).trans (hNorm.trans ?_)
    rw [mul_comm C, mul_assoc, ← hgnorm]
    exact mul_le_mul_right (hT hgM hgi hg0 hgq) _
  have ha₀ : N ^ (p - 1) ≠ 0 := (ENNReal.rpow_eq_zero_iff_of_pos hpq.sub_one_pos).not.2 hN0
  have haT : N ^ (p - 1) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hpq.sub_one_pos.le hN.ne).ne
  have hpN : N ^ p = N * N ^ (p - 1) := by
    calc
      _ = N ^ (1 + (p - 1)) := by rw [show 1 + (p - 1) = p by ring]
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hpq.sub_one_pos.le, ENNReal.rpow_one]
  rw [hpN] at hmain
  calc
    N = (N * N ^ (p - 1)) * (N ^ (p - 1))⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel ha₀ haT, mul_one]
    _ ≤ (C * eLpNorm f (ENNReal.ofReal p) volume * N ^ (p - 1)) *
        (N ^ (p - 1))⁻¹ := mul_le_mul_left hmain _
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel ha₀ haT, mul_one]

end IsotropicDrift.Foundations.DeRham
