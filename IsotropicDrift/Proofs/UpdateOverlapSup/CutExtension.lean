/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.Ch4.ZeroExtension
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Cut-off and extension by zero of a local `H¹` function

The `W^{1,p}((𝒦_n)ᶜ)` function to which `p.extension`(ii) is applied in "Supremum"
(Section 11): for `u ∈ H¹(V)` bounded on `V`, with `1_{Kᶜ}∇u ∈ L^q(V)`, and a Lipschitz
cut-off `η` of compact support in `V`, the zero extension of `η u` is a `W^{1,q}(Kᶜ)` function
for the closed set `K`, with weak gradient `η ∇u + u ∇η` (zero off `V`).
-/

public section

open MeasureTheory Set Filter PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- A function vanishing near `x` has zero classical gradient there. -/
theorem ovSup_gradient_zero_of_notMem_tsupport {ζ : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport ζ) : classicalGradient ζ x = 0 := by
  have hev : ζ =ᶠ[nhds x] (0 : Vec d → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  funext i
  simp only [classicalGradient, hev.fderiv_eq, fderiv_zero, zero_apply,
    Pi.zero_apply]

/-- A Lipschitz function has classical gradient of norm at most its Lipschitz constant. -/
theorem ovSup_classicalGradient_norm_le {η : Vec d → ℝ} {L : ℝ} (hη : EucLip L η) (hL : 0 ≤ L)
    (x : Vec d) : vecEuclideanNorm (classicalGradient η x) ≤ L := by
  by_cases hdif : DifferentiableAt ℝ η x
  · exact hη.vecEuclideanNorm_classicalGradient_le hL hdif
  · have hg : classicalGradient η x = 0 := by
      funext i
      rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hdif]
      rfl
    rw [hg, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hL

/-- **The cut-off and zero extension** (Section 11). -/
theorem ovSup_cutoff_w1p {V : Set (Vec d)} (hV : IsOpen V) {K : Set (Vec d)} (hK : IsClosed K)
    (u : H1Function V) {q : ℝ≥0∞} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hgrad : VecMemLp q V (vecIndicator Kᶜ u.grad))
    (hbdd : ∀ᵐ x ∂volume.restrict V, |u.toFun x| ≤ C₀)
    {η : Vec d → ℝ} {L : ℝ} (hη : EucLip L η) (hL : 0 ≤ L) (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hc : HasCompactSupport η) (hsub : tsupport η ⊆ V) :
    ∃ w : W1pFunction Kᶜ q,
      (∀ x, w.toFun x = V.indicator (fun x => η x * u.toFun x) x) ∧
      ∀ x, w.grad x = V.indicator
        (fun x => η x • u.grad x + u.toFun x • classicalGradient η x) x := by
  classical
  have hM : ∀ x, |η x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  let f := mulLip hV u hη hL hM
  have hf0 : ∀ x ∈ V, x ∉ tsupport η → f.toFun x = 0 := fun x _ hx => by
    show η x * u.toFun x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hw := hasWeakPartialDerivOn_univ_zeroExtend hV f hsub hc.isCompact hf0
  have hKc : IsOpen Kᶜ := hK.isOpen_compl
  have hVm := hV.measurableSet
  set μ : Measure (Vec d) := volume.restrict Kᶜ with hμ
  have hTs : MeasurableSet (tsupport η) := (isClosed_tsupport η).measurableSet
  have hTfin : μ (tsupport η) ≠ ∞ :=
    ne_top_of_le_ne_top hc.isCompact.measure_lt_top.ne
      (Measure.restrict_apply_le _ _ |>.trans le_rfl)
  have hbd1 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → |u.toFun x| ≤ C₀ :=
    (ae_restrict_iff' hVm).mp hbdd
  have hbdμ : ∀ᵐ x ∂μ, x ∈ V → |u.toFun x| ≤ C₀ := ae_restrict_of_ae hbd1
  -- the function
  have hfm : AEStronglyMeasurable (V.indicator f.toFun) volume :=
    ((memLp_indicator_iff_restrict hVm).2 f.memL2).aestronglyMeasurable
  have hmem : MemLp (V.indicator f.toFun) q μ := by
    refine MemLp.of_le (g := (tsupport η).indicator (fun _ => C₀))
      (memLp_indicator_const q hTs C₀ (Or.inr hTfin)) (hfm.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [hbdμ] with x hx
    by_cases hxV : x ∈ V
    · by_cases hxT : x ∈ tsupport η
      · rw [Set.indicator_of_mem hxV, Set.indicator_of_mem hxT]
        show ‖η x * u.toFun x‖ ≤ ‖C₀‖
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
        calc η x * |u.toFun x| ≤ 1 * C₀ :=
              mul_le_mul (h01 x).2 (hx hxV) (abs_nonneg _) zero_le_one
          _ = |C₀| := by rw [one_mul, abs_of_nonneg hC₀]
      · rw [Set.indicator_of_mem hxV, hf0 x hxV hxT, Set.indicator_of_notMem hxT]
    · rw [Set.indicator_of_notMem hxV]
      simp only [norm_zero]
      exact norm_nonneg _
  -- the gradient components
  have hcomp : ∀ (i : Fin d) (x : Vec d),
      (V.indicator f.grad x) i = V.indicator (fun x => f.grad x i) x := by
    intro i x
    by_cases hx : x ∈ V <;> simp [Set.indicator_of_mem, hx]
  have hum : AEStronglyMeasurable (V.indicator u.toFun) volume :=
    ((memLp_indicator_iff_restrict hVm).2 u.memL2).aestronglyMeasurable
  have hgm : ∀ i : Fin d, AEStronglyMeasurable (V.indicator (fun x => u.grad x i)) volume :=
    fun i => ((memLp_indicator_iff_restrict hVm).2 (u.gradMemL2 i)).aestronglyMeasurable
  have hgrad_mem : ∀ i : Fin d, MemLp (fun x => (V.indicator f.grad x) i) q μ := by
    intro i
    have hsplit : (fun x => (V.indicator f.grad x) i) = fun x =>
        η x * V.indicator (fun x => u.grad x i) x +
          V.indicator (fun x => u.toFun x) x * classicalGradient η x i := by
      funext x
      rw [hcomp]
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        show η x * u.grad x i + u.toFun x * classicalGradient η x i = _
        rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        simp
    rw [hsplit]
    refine MemLp.add ?_ ?_
    · refine MemLp.of_le (g := V.indicator (fun x => (vecIndicator Kᶜ u.grad x) i))
        (((memLp_indicator_iff_restrict hVm).2 (hgrad i)).mono_measure Measure.restrict_le_self)
        (((hη.continuous hL).aestronglyMeasurable.mul (hgm i)).mono_measure
          Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem hKc.measurableSet] with x hxK
      by_cases hxV : x ∈ V
      · rw [Set.indicator_of_mem hxV, Set.indicator_of_mem hxV]
        have : vecIndicator Kᶜ u.grad x = u.grad x := by simp [vecIndicator, hxK]
        rw [this, norm_mul, Real.norm_eq_abs (η x), abs_of_nonneg (h01 x).1]
        calc η x * ‖u.grad x i‖ ≤ 1 * ‖u.grad x i‖ :=
              mul_le_mul_of_nonneg_right (h01 x).2 (norm_nonneg _)
          _ = _ := one_mul _
      · rw [Set.indicator_of_notMem hxV, Set.indicator_of_notMem hxV]
        simp
    · have hcg : AEStronglyMeasurable (fun x => classicalGradient η x i) volume := by
        simpa only [classicalGradient_apply] using
          EucLip.aestronglyMeasurable_partialDeriv (η := η) i
      refine MemLp.of_le (g := (tsupport η).indicator (fun _ => C₀ * L))
        (memLp_indicator_const q hTs (C₀ * L) (Or.inr hTfin))
        ((hum.mul hcg).mono_measure (Measure.restrict_le_self (s := Kᶜ))) ?_
      filter_upwards [hbdμ] with x hx
      by_cases hxT : x ∈ tsupport η
      · rw [Set.indicator_of_mem hxT]
        by_cases hxV : x ∈ V
        · rw [Set.indicator_of_mem hxV, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀ hL)]
          exact mul_le_mul (hx hxV) ((abs_apply_le_vecEuclideanNorm _ i).trans
            (ovSup_classicalGradient_norm_le hη hL x)) (abs_nonneg _) hC₀
        · rw [Set.indicator_of_notMem hxV]
          simp only [zero_mul, norm_zero]
          exact norm_nonneg _
      · rw [Set.indicator_of_notMem hxT, ovSup_gradient_zero_of_notMem_tsupport hxT]
        simp
  have hweak : HasWeakGradientOn Kᶜ (V.indicator f.toFun) (V.indicator f.grad) := fun i => by
    have h := (hw i).restrict hKc (subset_univ _)
    simpa only [hcomp] using h
  exact ⟨⟨V.indicator f.toFun, V.indicator f.grad, hmem, hgrad_mem, hweak⟩,
    fun x => rfl, fun x => rfl⟩

end IsotropicDrift.UpdateOverlap

end
