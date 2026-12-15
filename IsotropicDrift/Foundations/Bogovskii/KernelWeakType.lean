/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelStopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Weak type for bounded cutoffs of a variable kernel

The weak-type constant uses the squared (L^2) operator bound and the
source-variable difference estimate. It is uniform in the pointwise
bound of the cutoff.
-/

public section

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE PDE.NewtonWeakType

private theorem ofReal_mul_measure_level_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg : AEMeasurable g μ) (t : ℝ) :
    ENNReal.ofReal t * μ {x | t < |g x|} ≤ ∫⁻ x, ‖g x‖ₑ ∂μ := by
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    (mul_meas_ge_le_lintegral₀ hg.enorm (ENNReal.ofReal t))
  intro x hx
  change t < |g x| at hx
  change ENNReal.ofReal t ≤ ‖g x‖ₑ
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal hx.le

/-- Chebyshev’s inequality for the quadratic moment at a positive real level. -/
theorem ofReal_sq_mul_measure_level_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg : AEMeasurable g μ) (t : ℝ) :
    ENNReal.ofReal t ^ 2 * μ {x | t < |g x|} ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    (mul_meas_ge_le_lintegral₀ (hg.enorm.pow_const 2) (ENNReal.ofReal t ^ 2))
  intro x hx
  change t < |g x| at hx
  change ENNReal.ofReal t ^ 2 ≤ ‖g x‖ₑ ^ 2
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx.le) _

/-- Divide a nonnegative estimate by a finite positive real level. -/
theorem cancel_level {t : ℝ} (ht : 0 < t)
    (B L : ℝ≥0∞) (h : ENNReal.ofReal t * B ≤ L) :
    B ≤ ENNReal.ofReal t⁻¹ * L := by
  rw [ENNReal.ofReal_inv_of_pos ht]
  calc
    B = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * B) := by
      rw [ENNReal.inv_mul_cancel_left (by simpa using ht) ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right h _

private theorem weakType_kernelIntegral_of_stopping {d : ℕ} (hd : 0 < d)
    {I : Box (Fin d)} {F : Vec d → Vec d} {t : ℝ} (S : CZStopping I F t)
    {K : Vec d → Vec d → ℝ} {A M : ℝ} {B : ℝ≥0∞}
    (hK : KernelSourceDifference (I : Set (Vec d)) K A M)
    (hF : ∀ i, IntegrableOn (fun x => F x i) (I : Set (Vec d))) (j : Fin d)
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn (I : Set (Vec d))) →
      (∫⁻ x in (I : Set (Vec d)), ‖kernelIntegral (I : Set (Vec d)) K g x‖ₑ ^ 2) ≤
        B * ∫⁻ x in (I : Set (Vec d)), ‖g x‖ₑ ^ 2) :
    (volumeOn (I : Set (Vec d))) {x | 2 * t < |kernelIntegral (I : Set (Vec d)) K (fun z => F z j) x|}
      ≤ (czDilateConst d + B * (2 : ℝ≥0∞) ^ d + 2 * ENNReal.ofReal (hormanderConst d * A)) *
        ENNReal.ofReal t⁻¹ *
          ∫⁻ z in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F z)) := by
  let V : Set (Vec d) := I
  let μ := volumeOn V
  let f (x : Vec d) := F x j
  let g (x : Vec d) := czGood S x j
  let b := f - g
  let T := kernelIntegral V K
  let L := ∫⁻ z in V, ENNReal.ofReal (vecEuclideanNorm (F z))
  let E := ⋃ k, czDilate S k
  have hV := I.measurableSet_coe
  have hE : MeasurableSet E := MeasurableSet.iUnion fun k => measurableSet_euclideanBall _ _
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict V) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact I.measure_coe_lt_top volume⟩
  have hgm : AEMeasurable g μ := aemeasurable_czGood_coord (S := S) hF j
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 2 ^ d * t := by
    have hae := ae_vecEuclideanNorm_czGood_le (S := S) hF
    rw [ae_restrict_iff' hV]
    filter_upwards [hae] with x hx hxV
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ _).trans (hx hxV)
  have hg₂ : MemLp g 2 μ := MemLp.of_bound hgm.aestronglyMeasurable _ hgb
  have hgi : IntegrableOn g V := hg₂.integrable (by norm_num)
  have hbi : IntegrableOn b V := (hF j).sub hgi
  have hTg := measurable_kernelIntegral V hK.measurable hgm
  have hTb := measurable_kernelIntegral V hK.measurable hbi.aemeasurable
  have hEbound : μ E ≤ czDilateConst d * ENNReal.ofReal t⁻¹ * L := by
    change (volume.restrict V) E ≤ _
    rw [Measure.restrict_apply' hV]
    exact (measure_mono inter_subset_left).trans
      ((measure_iUnion_le _).trans (tsum_volume_czDilate_le S hd))
  have hl₂ : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ≤ ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal t) * L := by
    have h := lintegral_vecNormSq_czGood_le (S := S) hF
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h
    change (∫⁻ x in V, ‖g x‖ₑ ^ 2) ≤ _
    refine (lintegral_mono (g := fun x => ENNReal.ofReal (vecNormSq (czGood S x))) fun x => ?_).trans h
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal (by
      rw [vecNormSq_eq_sum_sq]
      exact Finset.single_le_sum (f := fun i => (czGood S x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hgood : μ {x | t < |T g x|} ≤ B * (2 : ℝ≥0∞) ^ d * ENNReal.ofReal t⁻¹ * L := by
    have hb := (ofReal_sq_mul_measure_level_le hTg.aemeasurable t).trans
      ((h₂ g hg₂).trans (mul_le_mul_right hl₂ B))
    have hc := cancel_level S.lam_pos _ _
      (show ENNReal.ofReal t * (ENNReal.ofReal t * μ {x | t < |T g x|}) ≤
          ENNReal.ofReal t * (B * (2 : ℝ≥0∞) ^ d * L) by
        simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hb)
    rw [ENNReal.ofReal_inv_of_pos S.lam_pos, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simpa using S.lam_pos) ENNReal.ofReal_ne_top, one_mul] at hc
    exact cancel_level S.lam_pos _ _ hc |>.trans_eq (by ring)
  have hbad : μ ({x | t < |T b x|} \ E) ≤
      2 * ENNReal.ofReal (hormanderConst d * A) * ENNReal.ofReal t⁻¹ * L := by
    have hc := ofReal_mul_measure_level_le
      (μ := volumeOn (V \ E)) hTb.aemeasurable t
    have hEnd := lintegral_kernelIntegral_badPart_le hd S hK hF j hgi
    have he : μ ({x | t < |T b x|} \ E) = (volumeOn (V \ E)) {x | t < |T b x|} := by
      change (volume.restrict V) ({x | t < |T b x|} \ E) =
        (volume.restrict (V \ E)) {x | t < |T b x|}
      rw [Measure.restrict_apply ((measurableSet_lt measurable_const hTb.abs).diff hE),
        Measure.restrict_apply (measurableSet_lt measurable_const hTb.abs)]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq]
      tauto
    rw [he]
    exact cancel_level S.lam_pos _ _ (hc.trans hEnd) |>.trans_eq (by ring)
  let P := {x | 2 * t < |T f x|}
  have hsub : P ∩ V ⊆ {x | t < |T g x|} ∪ (E ∪ ({x | t < |T b x|} \ E)) := by
    intro x hx
    by_cases hEg : x ∈ E
    · exact Or.inr (Or.inl hEg)
    by_cases hG : t < |T g x|
    · exact Or.inl hG
    refine Or.inr (Or.inr ⟨?_, hEg⟩)
    have hEq : T b x = T f x - T g x := kernelIntegral_sub hV hK (hF j) hgi hx.2
    have htri := abs_add_le (T b x) (T g x)
    have htri' := htri
    rw [hEq, sub_add_cancel, ← hEq] at htri'
    have hPt : 2 * t < |T f x| := hx.1
    change t < |T b x|
    linarith only [hPt, htri', not_lt.mp hG]
  have hP : μ P = μ (P ∩ V) := by
    change (volume.restrict V) P = (volume.restrict V) (P ∩ V)
    rw [Measure.restrict_apply' (t := P) hV, Measure.restrict_apply' (t := P ∩ V) hV,
      inter_assoc, inter_self]
  change μ P ≤ _
  rw [hP]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hgood ((measure_union_le _ _).trans (add_le_add hEbound hbad))).trans_eq ?_
  dsimp only [L]
  ring

/-- Weak type ((1,1)) on a finite equal-side box for a bounded scalar
kernel whose (L^2) bound and first source difference are uniform. -/
theorem weakType_kernelIntegral {d : ℕ} (hd : 0 < d) (I : Box (Fin d)) {ℓ : ℝ}
    (hwidth : ∀ i, I.upper i - I.lower i = ℓ)
    {K : Vec d → Vec d → ℝ} {A M : ℝ} {B : ℝ≥0∞}
    (hK : KernelSourceDifference (I : Set (Vec d)) K A M)
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn (I : Set (Vec d))) →
      (∫⁻ x in (I : Set (Vec d)), ‖kernelIntegral (I : Set (Vec d)) K g x‖ₑ ^ 2) ≤
        B * ∫⁻ x in (I : Set (Vec d)), ‖g x‖ₑ ^ 2)
    {f : Vec d → ℝ} (hf : IntegrableOn f (I : Set (Vec d))) {t : ℝ} (ht : 0 < t) :
    (volumeOn (I : Set (Vec d))) {x | 2 * t < |kernelIntegral (I : Set (Vec d)) K f x|} ≤
      (1 + czDilateConst d + B * (2 : ℝ≥0∞) ^ d + 2 * ENNReal.ofReal (hormanderConst d * A)) *
        ENNReal.ofReal t⁻¹ * ∫⁻ x in (I : Set (Vec d)), ‖f x‖ₑ := by
  let V : Set (Vec d) := I
  let j : Fin d := ⟨0, hd⟩
  let F (x : Vec d) := f x • basisVec j
  have hfcoord (i : Fin d) : IntegrableOn (fun x => F x i) V := by
    change IntegrableOn (fun x => f x * basisVec j i) V
    exact hf.mul_const _
  have hFj : (fun x => F x j) = f := by
    funext x
    simp [F, basisVec]
  have hNorm (x : Vec d) : vecEuclideanNorm (F x) = |f x| := by
    change vecEuclideanNorm (f x • basisVec j) = |f x|
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, mul_one]
  by_cases hlarge : integralAverage V (fun x => |f x|) < t
  · obtain ⟨S⟩ := exists_czStopping hd I ℓ hwidth hfcoord (by simpa only [hNorm] using hlarge)
    have h := weakType_kernelIntegral_of_stopping hd S hK hfcoord j h₂
    simp only [hFj, hNorm, ← Real.norm_eq_abs, ofReal_norm] at h
    refine h.trans (mul_le_mul_left (mul_le_mul_left ?_ _) _)
    calc
      _ ≤ 1 + (czDilateConst d + B * (2 : ℝ≥0∞) ^ d +
          2 * ENNReal.ofReal (hormanderConst d * A)) := le_add_self
      _ = _ := by ring
  · have hvol : 0 < (volume V).toReal := volume_box_toReal_pos I
    have hreal : t * (volume V).toReal ≤ ∫ x in V, |f x| := by
      have h := le_of_not_gt hlarge
      unfold integralAverage at h
      rw [← div_eq_inv_mul] at h
      exact (le_div_iff₀ hvol).mp h
    have hμ : volume V ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x in V, ‖f x‖ₑ := by
      apply cancel_level ht
      have he := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul ht.le,
        ENNReal.ofReal_toReal (I.measure_coe_lt_top volume).ne,
        ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ => abs_nonneg _)] at he
      simpa only [← Real.norm_eq_abs, ofReal_norm] using he
    have hμ' : volumeOn V univ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x in V, ‖f x‖ₑ := by
      simpa only [volumeOn, Measure.restrict_apply_univ] using hμ
    refine (measure_mono (subset_univ _)).trans (hμ'.trans ?_)
    calc
      _ = 1 * ENNReal.ofReal t⁻¹ * ∫⁻ x in V, ‖f x‖ₑ := by rw [one_mul]
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left
        ((le_self_add.trans le_self_add).trans le_self_add) _) _

end IsotropicDrift.Foundations.Bogovskii
