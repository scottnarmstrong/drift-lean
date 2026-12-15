/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelBadPart
public import PDEFoundation.Analysis.Newtonian.WeakType.AssemblyFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Local weak type for bounded truncations

PDEFoundation supplies the stopping cubes, their good and bad pieces, and
the exceptional-set estimate. The truncation only needs a quadratic
bound and the integrated kernel difference on the corresponding exterior.
-/

public section

open BoxIntegral MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE PDE.NewtonWeakType

/-- The upper distribution tail is controlled by the first extended moment. -/
theorem measure_lt_le_mul_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℝ≥0∞} (hF : AEMeasurable F μ)
    {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    μ {x | a < F x} ≤ a⁻¹ * ∫⁻ x, F x ∂μ := by
  calc
    _ = a⁻¹ * (a * μ {x | a < F x}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul]
    _ ≤ _ := by
      apply mul_le_mul_right
      refine (mul_le_mul_right (measure_mono ?_) a).trans (mul_meas_ge_le_lintegral₀ hF a)
      exact fun x hx => (show a < F x from hx).le

private theorem eLp_mass_good_coord {d : ℕ} {I : Box (Fin d)} {F : Vec d → Vec d}
    {lam : ℝ} (S : CZStopping I F lam) (hF : ∀ i, Integrable (fun x => F x i))
    (hF0 : ∀ x ∉ (I : Set (Vec d)), F x = 0) (i : Fin d) :
    Integrable (fun x => czGood S x i) ∧
      (∫⁻ x, ‖czGood S x i‖ₑ ^ 2) ≤ ENNReal.ofReal (2 ^ d * lam) *
        ∫⁻ x in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F x)) := by
  let Q := (I : Set (Vec d))
  have hFI : ∀ i, IntegrableOn (fun x => F x i) Q := fun i => (hF i).integrableOn
  have hG0 : ∀ x ∉ Q, czGood S x = 0 := fun x hx =>
    (czGood_of_notMem S fun j hj => hx (czCube_subset_root S j hj)).trans (hF0 x hx)
  have hGe : (fun x => czGood S x i) = Q.indicator (fun x => czGood S x i) := by
    funext x
    by_cases hx : x ∈ Q
    · exact (indicator_of_mem hx (fun x => czGood S x i)).symm
    · rw [indicator_of_notMem hx, hG0 x hx, Pi.zero_apply]
  have hgm : AEMeasurable (fun x => czGood S x i) (volume.restrict Q) :=
    aemeasurable_czGood_coord hFI i
  have hL1 : (∫⁻ x in Q, ‖czGood S x i‖ₑ) < ⊤ := by
    have h := lintegral_vecEuclideanNorm_czGood_le (S := S) hFI
    have hfin := (integrable_vecEuclideanNorm_of_coord (μ := volume.restrict Q) F hFI).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hfin
    refine (lintegral_mono (fun x => ?_)).trans_lt (h.trans_lt ?_)
    · change ‖czGood S x i‖ₑ ≤ ENNReal.ofReal (vecEuclideanNorm (czGood S x))
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_apply_le_vecEuclideanNorm _ _)
    · simpa only [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)] using hfin
  constructor
  · rw [hGe, integrable_indicator_iff I.measurableSet_coe]
    exact ⟨hgm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 hL1⟩
  · have he : (∫⁻ x, ‖czGood S x i‖ₑ ^ 2) = ∫⁻ x in Q, ‖czGood S x i‖ₑ ^ 2 := by
      rw [← lintegral_indicator I.measurableSet_coe]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Q
      · exact (indicator_of_mem hx (fun x => ‖czGood S x i‖ₑ ^ 2)).symm
      · rw [indicator_of_notMem hx, hG0 x hx, Pi.zero_apply, enorm_zero, zero_pow two_ne_zero]
    rw [he]
    refine (lintegral_mono (fun x => ?_)).trans (lintegral_vecNormSq_czGood_le (S := S) hFI)
    change ‖czGood S x i‖ₑ ^ 2 ≤ ENNReal.ofReal (vecNormSq (czGood S x))
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← vecEuclideanNorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (abs_apply_le_vecEuclideanNorm _ _) 2)

/-- In the stopping-cube regime, a bounded truncation obeys a weak
(L^1) bound from a quadratic bound and the exterior difference estimate.
The component of the data is selected by (i). -/
theorem volume_kernelIntegral_gt_le_of_stopping {d : ℕ} (hd : 0 < d)
    {I : Box (Fin d)} {F : Vec d → Vec d} {lam : ℝ} (S : CZStopping I F lam)
    (hF : ∀ i, Integrable (fun x => F x i))
    (hF0 : ∀ x ∉ (I : Set (Vec d)), F x = 0)
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {D : Set (Vec d)} (_hD : MeasurableSet D)
    (L H : ℝ≥0∞)
    (hL : ∀ {g : Vec d → ℝ}, Integrable g → (∀ x ∉ (I : Set (Vec d)), g x = 0) →
      (∫⁻ x in D, ‖kernelIntegral K g x‖ₑ ^ 2) ≤ L * ∫⁻ x, ‖g x‖ₑ ^ 2)
    (hH : ∀ c ∈ (I : Set (Vec d)), ∀ {r : ℝ}, 0 < r → ∀ y ∈ (I : Set (Vec d)),
      vecEuclideanNorm (y - c) ≤ r →
      (∫⁻ x in D \ euclideanBall c (2 * r), ‖K x y - K x c‖ₑ) ≤ H)
    (i : Fin d) :
    volume {x | x ∈ D ∧ lam < |kernelIntegral K (fun y => F y i) x|} ≤
      (L * ENNReal.ofReal ((2 : ℝ) ^ d * 4) +
        ENNReal.ofReal ((2 : ℝ) ^ d) * czDilateConst d + 4 * H) *
        ENNReal.ofReal lam⁻¹ *
        ∫⁻ x in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F x)) := by
  let E := czExceptional S
  let G := fun x => czGood S x i
  let b := fun j x => czBad S j x i
  let N := ∫⁻ x in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F x))
  have hlam := S.lam_pos
  have hlf : ∀ j, IntegrableOn (fun x => F x j) (I : Set (Vec d)) := fun j => (hF j).integrableOn
  have hN : N < ⊤ := by
    have h := (integrable_vecEuclideanNorm_of_coord F hlf).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h
    simpa only [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)] using h
  have hbi (j : S.ι) : Integrable (b j) := integrable_czBad_coord hlf j i
  have hbMass : (tsum fun j => ∫⁻ y, ‖b j y‖ₑ) ≤ 2 * N := by
    refine (ENNReal.tsum_le_tsum (fun j => lintegral_mono (fun y => ?_))).trans
      (tsum_lintegral_vecEuclideanNorm_czBad_le (S := S) hlf)
    change ‖czBad S j y i‖ₑ ≤ ENNReal.ofReal (vecEuclideanNorm (czBad S j y))
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_apply_le_vecEuclideanNorm _ _)
  have hsumMass : (tsum fun j => ∫⁻ y, ‖b j y‖ₑ) < ⊤ :=
    hbMass.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hN)
  have hGi : Integrable G := (eLp_mass_good_coord S hF hF0 i).1
  have hG0 : ∀ x ∉ (I : Set (Vec d)), G x = 0 := fun x hx => by
    change czGood S x i = 0
    rw [czGood_of_notMem S (fun j hj => hx (czCube_subset_root S j hj)), hF0 x hx, Pi.zero_apply]
  let bsum := fun x => F x i - G x
  have hs : (fun x => tsum fun j => b j x) = bsum := by
    funext x
    exact (Pi.hasSum.mp (hasSum_czBad S x) i).tsum_eq
  have hsplit (x : Vec d) :
      kernelIntegral K (fun y => F y i) x = kernelIntegral K G x +
        tsum (fun j => kernelIntegral K (b j) x) := by
    have hsum : Integrable bsum := (hF i).sub hGi
    rw [← kernelIntegral_tsum hK hB hbi hsumMass, hs,
      ← kernelIntegral_add hK hB hGi hsum]
    apply congrArg (fun f => kernelIntegral K f x)
    funext y
    change F y i = G y + (F y i - G y)
    ring
  have hbad (j : S.ι) : (∫⁻ x in D \ E, ‖kernelIntegral K (b j) x‖ₑ) ≤
      H * ∫⁻ y, ‖b j y‖ₑ := by
    have hc : czCenter S j ∈ (S.cube j : Set (Vec d)) := by
      rw [Box.mem_coe, Box.mem_def]
      intro n
      unfold czCenter boxCenter
      exact ⟨by linarith [(S.cube j).lower_lt_upper n],
        by linarith [(S.cube j).lower_lt_upper n]⟩
    apply lintegral_kernelIntegral_le_of_mean_zero hK hB (hbi j)
      (integral_czBad_coord hlf j i) (Q := (S.cube j : Set (Vec d)))
      (fun y hy => by simp only [b, czBad_of_notMem S hy, Pi.zero_apply]) (czCenter S j)
    intro y hy
    refine (lintegral_mono_set ?_).trans
      (hH _ (czCube_subset_root S j hc) (czRadius_pos S hd j) y (czCube_subset_root S j hy)
        (vecEuclideanNorm_sub_czCenter_le S hd hy))
    intro x hx
    refine ⟨hx.1, fun hxB => hx.2 (mem_iUnion_of_mem j ?_)⟩
    show x ∈ czBigDilate S j
    unfold czBigDilate
    have hp := czRadius_pos S hd j
    exact euclideanBall_mono (by positivity : 0 ≤ 2 * czRadius S j)
      (by linarith only [hp] : 2 * czRadius S j ≤ 2 * (2 * czRadius S j)) hxB
  let Bsum := fun x => tsum fun j => ‖kernelIntegral K (b j) x‖ₑ
  have hBm : Measurable Bsum := Measurable.tsum fun j =>
    (measurable_kernelIntegral_of_integrable hK (hbi j)).enorm
  have hBmass : (∫⁻ x in D \ E, Bsum x) ≤ H * (2 * N) := by
    rw [show (∫⁻ x in D \ E, Bsum x) =
        tsum (fun j => ∫⁻ x in D \ E, ‖kernelIntegral K (b j) x‖ₑ) from
      lintegral_tsum fun j => (measurable_kernelIntegral_of_integrable hK (hbi j)).enorm.aemeasurable]
    exact (ENNReal.tsum_le_tsum hbad).trans (by rw [ENNReal.tsum_mul_left]; gcongr)
  have hGm : Measurable (kernelIntegral K G) := measurable_kernelIntegral_of_integrable hK hGi
  have hhalf : 0 < lam / 2 := by positivity
  let a := ENNReal.ofReal (lam / 2)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hhalf).ne'
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  let Egood := {x | x ∈ D ∧ a ^ 2 < ‖kernelIntegral K G x‖ₑ ^ 2}
  let Ebad := {x | x ∈ D \ E ∧ a < Bsum x}
  have hcover : {x | x ∈ D ∧ lam < |kernelIntegral K (fun y => F y i) x|} ⊆ (Egood ∪ E) ∪ Ebad := by
    intro x hx
    rcases hx with ⟨hxD, hxlam⟩
    by_cases hxe : x ∈ E
    · exact Or.inl (Or.inr hxe)
    by_cases hxg : lam / 2 < |kernelIntegral K G x|
    · refine Or.inl (Or.inl ⟨hxD, ?_⟩)
      rw [Real.enorm_eq_ofReal_abs]
      change ENNReal.ofReal (lam / 2) ^ 2 < ENNReal.ofReal |kernelIntegral K G x| ^ 2
      rw [← ENNReal.ofReal_pow hhalf.le, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (hhalf.trans hxg))).2
        (pow_lt_pow_left₀ hxg hhalf.le two_ne_zero)
    · refine Or.inr ⟨⟨hxD, hxe⟩, ?_⟩
      have ht := abs_add_le (kernelIntegral K G x) (tsum fun j => kernelIntegral K (b j) x)
      rw [hsplit x] at hxlam
      have hh : lam / 2 < |tsum fun j => kernelIntegral K (b j) x| := by
        linarith only [ht, hxlam, le_of_not_gt hxg]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hhalf.trans hh)).2 hh).trans_le (by
        rw [← Real.enorm_eq_ofReal_abs]
        exact enorm_tsum_le_tsum_enorm)
  have hgood : volume Egood ≤ (a ^ 2)⁻¹ * (L * ENNReal.ofReal (2 ^ d * lam) * N) := by
    have hM := measure_lt_le_mul_lintegral (volume.restrict D)
      (F := fun x => ‖kernelIntegral K G x‖ₑ ^ 2) (hGm.enorm.pow_const (2 : ℕ)).aemeasurable
      (pow_ne_zero 2 ha) (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr ha')).ne
    have he : volume Egood = (volume.restrict D) {x | a ^ 2 < ‖kernelIntegral K G x‖ₑ ^ 2} := by
      rw [Measure.restrict_apply
        (measurableSet_lt measurable_const (hGm.enorm.pow_const (2 : ℕ))), inter_comm]
      rfl
    rw [he]
    exact hM.trans (mul_le_mul_right (((hL hGi hG0).trans
      (mul_le_mul_right (eLp_mass_good_coord S hF hF0 i).2 L)).trans_eq
        (mul_assoc _ _ _).symm) _)
  have hbadset : volume Ebad ≤ a⁻¹ * (H * (2 * N)) := by
    have hM := measure_lt_le_mul_lintegral (volume.restrict (D \ E))
      hBm.aemeasurable ha ha'
    have he : volume Ebad = (volume.restrict (D \ E)) {x | a < Bsum x} := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hBm), inter_comm]
      rfl
    rw [he]
    exact hM.trans (mul_le_mul_right hBmass _)
  have hvolE := volume_czExceptional_le (S := S) hd
  change volume E ≤ ENNReal.ofReal (2 ^ d) * (czDilateConst d * ENNReal.ofReal lam⁻¹ * N) at hvolE
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hgood hvolE) hbadset).trans_eq ?_)
  have hscale₁ : a⁻¹ = 2 * ENNReal.ofReal lam⁻¹ := by
    change (ENNReal.ofReal (lam / 2))⁻¹ = _
    rw [← ENNReal.ofReal_inv_of_pos hhalf, inv_div, div_eq_mul_inv,
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
  have hscale₂ : (a ^ 2)⁻¹ * ENNReal.ofReal (2 ^ d * lam) =
      ENNReal.ofReal ((2 : ℝ) ^ d * 4) * ENNReal.ofReal lam⁻¹ := by
    change (ENNReal.ofReal (lam / 2) ^ 2)⁻¹ * _ = _
    rw [← ENNReal.ofReal_pow hhalf.le, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hhalf),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [show (a ^ 2)⁻¹ * (L * ENNReal.ofReal (2 ^ d * lam) * N) =
      L * ((a ^ 2)⁻¹ * ENNReal.ofReal (2 ^ d * lam)) * N by ac_rfl,
    hscale₂, hscale₁]
  ring

end IsotropicDrift.Foundations.DeRham
