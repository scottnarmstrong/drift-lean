/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ScaleKernelOperator
public import IsotropicDrift.Foundations.DeRham.ScaleKernelHormander
public import IsotropicDrift.Foundations.DeRham.KernelDuality
public import IsotropicDrift.Foundations.DeRham.KernelStrong
public import IsotropicDrift.Foundations.DeRham.KernelWeakTypeScalar
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Calderón–Zygmund estimate for the cancelled ray mixture

The uniform (L^2) estimate, the adjoint's integrated kernel difference,
and the stopping-cube decomposition give the local (L^p) estimate
needed for the singular term of the derivative.
-/

public section

open BoxIntegral MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE PDE.NewtonWeakType

private theorem exists_vecEuclidean_lipschitz_profile {d : ℕ} {k : Vec d → ℝ}
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v, |k u - k v| ≤ L * vecEuclideanNorm (u - v) := by
  obtain ⟨L, hL⟩ := (hk.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hkc.fderiv ℝ)
  have hL₀ := (norm_nonneg _).trans (hL 0)
  refine ⟨L, hL₀, fun u v => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (x := v) (y := u)
    (fun x _ => hk.differentiable one_ne_zero x) (fun x _ => hL x)
    (convex_univ : Convex ℝ (univ : Set (Vec d))) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) hL₀)

private theorem sqrt_sq_mul_bound {A x y : ℝ≥0∞} (h : x ^ 2 ≤ A * y ^ 2) :
    x ≤ A ^ (1 / 2 : ℝ) * y := by
  have hroot (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh := ENNReal.rpow_le_rpow h hhalf
  simpa only [hroot, ENNReal.mul_rpow_of_nonneg _ _ hhalf] using hh

private theorem compactSupport_of_support_in_box {d : ℕ} {I : Box (Fin d)}
    {f : Vec d → ℝ} (hf : ∀ x ∉ (I : Set (Vec d)), f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro I.isCompact_Icc fun x hx =>
    hf x (fun h => hx (Box.coe_subset_Icc h))

/-- The cancelled affine mixture has an (L^p) bound for every finite
(p ge 2) on a fixed enclosing box, uniformly in the lower truncation. -/
theorem exists_uniform_eLpNorm_affineScaleKernel_le {d : ℕ} (hd : 0 < d)
    {I : Box (Fin d)} (s : ℝ) (hs : ∀ i, I.upper i - I.lower i = s)
    {R : ℝ} (hR : 0 < R) (hIR : ∀ x ∈ (I : Set (Vec d)), vecEuclideanNorm x ≤ R)
    {k : Vec d → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    (hkzero : ∫ x, k x = 0) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ {f : Vec d → ℝ}, Integrable f → (∀ x ∉ (I : Set (Vec d)), f x = 0) →
        MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (kernelIntegral (affineScaleKernel ε k) f) (ENNReal.ofReal p)
            (volume.restrict (I : Set (Vec d))) ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero d := ⟨hd.ne'⟩
  let U := (I : Set (Vec d))
  let μ := (volume : Measure (Vec d)).restrict U
  have hU : MeasurableSet U := I.measurableSet_coe
  have hUfin : volume U < ⊤ := I.measure_coe_lt_top volume
  obtain ⟨A, hA, hA₂⟩ := exists_uniform_eLpNorm_sq_affineScaleKernel_le hk hkc hkzero
  let L := max (A ^ (1 / 2 : ℝ)) 1
  have hL : L < ⊤ :=
    max_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA.ne) ENNReal.one_lt_top
  have hL₁ : 1 ≤ L := le_max_right _ _
  obtain ⟨B, hB⟩ := hk.continuous.bounded_above_of_compact_support hkc
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hB' (x : Vec d) : |k x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  have hForward (ε : ℝ) (hε : 0 < ε) {f : Vec d → ℝ}
      (hf : Integrable f) (hfU : ∀ x ∉ U, f x = 0) (hf₂ : MemLp f 2 volume) :
      eLpNorm (kernelIntegral (affineScaleKernel ε k) f) 2 μ ≤ L * eLpNorm f 2 volume := by
    apply eLpNorm_kernelIntegral_le_of_smooth (measurable_affineScaleKernel hk.continuous.measurable)
      (abs_affineScaleKernel_le hε hB₀ hB') hUfin hL _ hf hf₂ (compactSupport_of_support_in_box hfU)
    intro g hg hgc
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((sqrt_sq_mul_bound (hA₂ hg hgc hε)).trans (mul_le_mul_left (le_max_left _ _) _))
  rcases hp.eq_or_lt with rfl | hp'
  · refine ⟨L, hL, ?_⟩
    intro ε hε f hf hfU hf₂
    simpa only [ENNReal.ofReal_ofNat] using hForward _ hε hf hfU
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : 1 < q := hpq.symm.lt
  have hq₂ : q < 2 := by
    rw [hpq.conjugate_eq, div_lt_iff₀ hpq.sub_one_pos]
    linarith only [hp']
  obtain ⟨M, hM⟩ := hkc.exists_bound_of_continuousOn
    (f := fun x : Vec d => vecEuclideanNorm x) continuous_vecEuclideanNorm.continuousOn
  let M' := max M 0
  have hM' : ∀ y, k y ≠ 0 → vecEuclideanNorm y ≤ M' := fun y hy => by
    have hh := hM y (subset_tsupport k hy)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)] at hh
    exact hh.trans (le_max_left _ _)
  have hRM : 0 < R + M' := add_pos_of_pos_of_nonneg hR (le_max_right _ _)
  obtain ⟨J, hJ, hLip⟩ := exists_vecEuclidean_lipschitz_profile (hk.of_le (by simp)) hkc
  let H := ENNReal.ofReal (hormanderConst d * (2 * J * (2 * (R + M')) ^ (d + 1)))
  let W := L ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ d * 4) +
    ENNReal.ofReal ((2 : ℝ) ^ d) * czDilateConst d + 4 * H + volume U * (volume U)⁻¹
  have hU₀ : volume U ≠ 0 := by
    have h := volume_box_toReal_pos I
    intro hz
    change 0 < (volume U).toReal at h
    rw [hz, ENNReal.toReal_zero] at h
    exact (lt_irrefl _) h
  have hW : W < ⊤ := by
    dsimp only [W]
    rw [ENNReal.mul_inv_cancel hU₀ hUfin.ne]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top hL) ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩,
        ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩, ENNReal.one_lt_top⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (volume_euclideanBall_ne_top (0 : Vec d) zero_le_one))
  let C := (ENNReal.ofReal q * (2 * W * ENNReal.ofReal (q - 1)⁻¹ +
    4 * L ^ 2 * ENNReal.ofReal (2 - q)⁻¹)) ^ (1 / q)
  have hC : C < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans hq).le)
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hW) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hL))
        ENNReal.ofReal_lt_top⟩)).ne
  refine ⟨C, hC, ?_⟩
  intro ε hε f hf hfU hfp
  let K := affineScaleKernel ε k
  let Kt := fun x y => K y x
  have hK : Measurable (Function.uncurry K) := measurable_affineScaleKernel hk.continuous.measurable
  have hKt : Measurable (Function.uncurry Kt) := hK.comp measurable_swap
  have hKb := abs_affineScaleKernel_le hε hB₀ hB'
  have hKtb (x y : Vec d) : |Kt x y| ≤ ε⁻¹ ^ (d + 1) * B := hKb y x
  have hT₂ {g : Vec d → ℝ} (hg : Integrable g) (hgU : ∀ x ∉ U, g x = 0) :
      (∫⁻ x in U, ‖kernelIntegral Kt g x‖ₑ ^ 2) ≤ L ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    have hm : AEStronglyMeasurable (kernelIntegral Kt g) μ :=
      (measurable_kernelIntegral_of_integrable hKt hg).aestronglyMeasurable
    rw [← eLpNorm_two_sq_eq hm, ← eLpNorm_two_sq_eq hg.aestronglyMeasurable]
    by_cases hg₂ : MemLp g 2 volume
    · have he : eLpNorm (kernelIntegral Kt g) 2 μ ≤ L * eLpNorm g 2 volume := by
        simpa only [ENNReal.ofReal_ofNat] using
          eLpNorm_kernelIntegral_le_of_transpose hKt hKtb hU hU hUfin le_rfl
            Real.HolderConjugate.two_two L
            (fun {u} _ hu huU hu₂ => by
              have h₂ : MemLp u 2 volume := by simpa only [ENNReal.ofReal_ofNat] using hu₂
              simpa only [ENNReal.ofReal_ofNat] using hForward ε hε hu huU h₂)
            hg hgU (by simpa only [ENNReal.ofReal_ofNat] using hg₂)
      rw [← mul_pow]
      exact pow_le_pow_left' he 2
    · have htop : eLpNorm g 2 volume = ⊤ := top_le_iff.mp (not_lt.mp hg₂)
      rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top
        (pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le hL₁)))]
      exact le_top
  have hH (c : Vec d) (hc : c ∈ U) {r : ℝ} (hr : 0 < r) (y : Vec d) (hy : y ∈ U)
      (hyc : vecEuclideanNorm (y - c) ≤ r) :
      (∫⁻ x in U \ euclideanBall c (2 * r), ‖Kt x y - Kt x c‖ₑ) ≤ H := by
    have hdist : vecEuclideanNorm (c - y) ≤ r := by rwa [vecEuclideanNorm_sub_comm c y]
    have hh := lintegral_affineScaleKernel_sub_left_exterior_le hk.continuous hε hJ hRM
      hM' hLip (hIR c hc) (hIR y hy) hr hdist
    refine (lintegral_mono_set (sdiff_subset_compl U (euclideanBall c (2 * r)))).trans ?_
    simpa only [Kt, K, Real.enorm_eq_ofReal_abs, abs_sub_comm] using hh
  apply eLpNorm_kernelIntegral_le_of_transpose hK hKb hU hU hUfin hp hpq C _ hf hfU hfp
  intro g hgm hgi hgU _
  exact eLpNorm_kernelIntegral_le_of_weak_and_two hKt hKtb W (L ^ 2)
    (measure_kernelIntegral_gt_le hd s hs hKt hKtb hU (L ^ 2) H hT₂ hH)
    hT₂ hq hq₂ hgm hgi hgU

end IsotropicDrift.Foundations.DeRham
