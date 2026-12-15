/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelWeakType

/-!
# Weak type for scalar compact kernel data on a fixed box

This specializes the stopping argument to one coordinate and
handles heights below the root mean by the finite observation volume.
-/

public section

open BoxIntegral MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE PDE.NewtonWeakType

/-- A bounded spatial truncation with a local quadratic bound and
integrated exterior differences has a weak (L^1) bound on scalar data
supported in a fixed box. -/
theorem measure_kernelIntegral_gt_le {d : ℕ} (hd : 0 < d) {I : Box (Fin d)}
    (s : ℝ) (hs : ∀ i, I.upper i - I.lower i = s)
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {D : Set (Vec d)} (hD : MeasurableSet D)
    (L H : ℝ≥0∞)
    (hL : ∀ {g : Vec d → ℝ}, Integrable g → (∀ x ∉ (I : Set (Vec d)), g x = 0) →
      (∫⁻ x in D, ‖kernelIntegral K g x‖ₑ ^ 2) ≤ L * ∫⁻ x, ‖g x‖ₑ ^ 2)
    (hH : ∀ c ∈ (I : Set (Vec d)), ∀ {r : ℝ}, 0 < r → ∀ y ∈ (I : Set (Vec d)),
      vecEuclideanNorm (y - c) ≤ r →
      (∫⁻ x in D \ euclideanBall c (2 * r), ‖K x y - K x c‖ₑ) ≤ H)
    {f : Vec d → ℝ} (hf : Integrable f) (hfI : ∀ x ∉ (I : Set (Vec d)), f x = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (volume.restrict D) {x | lam < |kernelIntegral K f x|} ≤
      (L * ENNReal.ofReal ((2 : ℝ) ^ d * 4) +
        ENNReal.ofReal ((2 : ℝ) ^ d) * czDilateConst d + 4 * H +
        volume D * (volume (I : Set (Vec d)))⁻¹) *
        ENNReal.ofReal lam⁻¹ * ∫⁻ x, ‖f x‖ₑ := by
  let i : Fin d := ⟨0, hd⟩
  let F : Vec d → Vec d := fun x => f x • basisVec i
  have hFi (j : Fin d) : Integrable (fun x => F x j) := by
    simpa only [F, Pi.smul_apply, smul_eq_mul] using hf.mul_const (basisVec i j)
  have hFs : ∀ x ∉ (I : Set (Vec d)), F x = 0 := fun x hx => by
    simp only [F, hfI x hx, zero_smul]
  have hFcoord : (fun x => F x i) = f := by
    funext x
    simp only [F, Pi.smul_apply, smul_eq_mul, basisVec_apply, ↓reduceIte, mul_one]
  have hFnorm (x : Vec d) : vecEuclideanNorm (F x) = |f x| := by
    dsimp only [F]
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, mul_one]
  let N := ∫⁻ x, ‖f x‖ₑ
  have hmass : (∫⁻ x in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F x))) = N := by
    simp_rw [hFnorm, ← Real.enorm_eq_ofReal_abs]
    rw [← lintegral_indicator I.measurableSet_coe]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ (I : Set (Vec d))
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hfI x hx, enorm_zero]
  have hTm : Measurable (kernelIntegral K f) := measurable_kernelIntegral_of_integrable hK hf
  have htail : MeasurableSet {x | lam < |kernelIntegral K f x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hTm)
  rw [Measure.restrict_apply htail, inter_comm]
  by_cases hroot : integralAverage (I : Set (Vec d)) (fun x => vecEuclideanNorm (F x)) < lam
  · obtain ⟨S⟩ := exists_czStopping hd I s hs (fun j => (hFi j).integrableOn) hroot
    have h := volume_kernelIntegral_gt_le_of_stopping hd S hFi hFs hK hB hD L H hL hH i
    rw [hFcoord, hmass] at h
    exact h.trans (mul_le_mul_left (mul_le_mul_left (le_self_add : _ ≤ _ + _) _) _)
  · let V := volume (I : Set (Vec d))
    have hV : 0 < V.toReal := volume_box_toReal_pos I
    have hV₁ : V ≠ ⊤ := (I.measure_coe_lt_top volume).ne
    have haver : V.toReal⁻¹ * (∫ x, |f x|) =
        integralAverage (I : Set (Vec d)) (fun x => vecEuclideanNorm (F x)) := by
      unfold integralAverage
      simp_rw [hFnorm]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hfI x hx, abs_zero])]
    have hineq : lam * V.toReal ≤ ∫ x, |f x| := by
      have h := le_of_not_gt hroot
      rw [← haver, ← div_eq_inv_mul] at h
      exact (le_div_iff₀ hV).1 h
    have hN : ENNReal.ofReal (∫ x, |f x|) = N := by
      rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.norm_eq_abs] using hf.norm)
        (ae_of_all _ fun x => abs_nonneg (f x))]
      simp only [N, Real.enorm_eq_ofReal_abs]
    have hVN : ENNReal.ofReal lam * V ≤ N := by
      rw [← ENNReal.ofReal_toReal hV₁, ← ENNReal.ofReal_mul hlam.le, ← hN]
      exact ENNReal.ofReal_le_ofReal hineq
    have hscale : 1 ≤ V⁻¹ * ENNReal.ofReal lam⁻¹ * N := by
      have hl := (ENNReal.ofReal_pos.mpr hlam).ne'
      have hv0 : V ≠ 0 := by intro hz; simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at hV
      rw [ENNReal.ofReal_inv_of_pos hlam]
      refine le_trans ?_ (mul_le_mul_right hVN _)
      rw [mul_assoc, ← mul_assoc ((ENNReal.ofReal lam)⁻¹),
        ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul,
        ENNReal.inv_mul_cancel hv0 hV₁]
    calc
      _ ≤ volume D := measure_mono inter_subset_left
      _ ≤ volume D * (V⁻¹ * ENNReal.ofReal lam⁻¹ * N) :=
        (mul_one (volume D)).symm.le.trans (mul_le_mul_right hscale _)
      _ = (volume D * V⁻¹) * ENNReal.ofReal lam⁻¹ * N := by ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left le_add_self _) _

end IsotropicDrift.Foundations.DeRham
