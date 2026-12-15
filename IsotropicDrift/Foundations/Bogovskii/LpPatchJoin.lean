/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularSplit
public import IsotropicDrift.Foundations.Bogovskii.SupportedExtension
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryAdd
import IsotropicDrift.Foundations.Bogovskii.AveragingDensity

/-!
# Joining finite-exponent divergence solutions

The two scalar pieces use the same mass-transfer formulas
at every exponent. The local zero-boundary representatives can
therefore be combined by zero extension and addition.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The finite-exponent local divergence estimate, used in the
induction over the annular cover. -/
@[expose] def hasLpDivergenceEstimate {d : ℕ} (U : Set (Vec d)) (p r : ℝ≥0∞) : Prop :=
  ∃ C C₂ : ℝ≥0∞, C ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
    ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn U) → (∫ x in U, f x) = 0 →
      ∃ w : Fin d → W1pFunction U p, (∀ i, (w i).HasSupportedSmoothApproximation) ∧
        (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
        (∀ i j, eLpNorm (fun x => (w i).grad x j) p (volumeOn U) ≤ C * eLpNorm f p (volumeOn U)) ∧
        ∀ i, eLpNorm (w i) r (volumeOn U) ≤ C₂ * eLpNorm f r (volumeOn U)

private theorem eLpNorm_indicator_eq_of_support {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {f : Vec d → ℝ} (hf : ∀ x ∉ U, f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p (volumeOn U) = eLpNorm f p volume := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf x hx]

/-- The simultaneous divergence and value estimates survive a union across a nonempty
open overlap. -/
theorem hasLpDivergenceEstimate_union {d : ℕ} {U V : Set (Vec d)} {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hr₁ : 1 ≤ r) (hrp : r ≤ p) (hU : IsOpen U) (hV : IsOpen V) (hUV : (U ∩ V).Nonempty)
    (hUfin : volume U ≠ ⊤) (hVfin : volume V ≠ ⊤)
    (hsolveU : hasLpDivergenceEstimate U p r) (hsolveV : hasLpDivergenceEstimate V p r) :
    hasLpDivergenceEstimate (U ∪ V) p r := by
  obtain ⟨C₁, B₁, hC₁, hB₁, hsolve₁⟩ := hsolveU
  obtain ⟨C₂, B₂, hC₂, hB₂, hsolve₂⟩ := hsolveV
  obtain ⟨θ, hθ, hθc, hθs, _, hθm⟩ :=
    exists_contDiff_integral_eq_one_tsupport_subset (hU.inter hV) hUV
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθ₂ : MemLp θ p volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  let W := U ∪ V
  have hW := hU.union hV
  have hWfin : volume W ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hUfin, hVfin⟩) (measure_union_le _ _)
  let C := 1 + volume U ^ (1 - 1 / p.toReal) * eLpNorm θ p volume
  have hp₁ : 1 ≤ p := Fact.out
  have hpR : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp hp₁
  have hPow : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : 0 < p.toReal)).mpr (by simpa only [one_mul] using hpR))
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hPow hUfin) hθ₂.eLpNorm_ne_top⟩
  have hrR : 1 ≤ r.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (ne_top_of_le_ne_top hp hrp) hr₁
  have hrPow : 0 ≤ 1 - 1 / r.toReal := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : 0 < r.toReal)).mpr (by simpa only [one_mul] using hrR))
  let B := 1 + volume U ^ (1 - 1 / r.toReal) * eLpNorm θ r volume
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hrPow hUfin)
      (hθ.continuous.memLp_of_hasCompactSupport (p := r) hθc).eLpNorm_ne_top⟩
  refine ⟨(C₁ + C₂) * C, (B₁ + B₂) * B,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩) hC,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩) hB, ?_⟩
  intro f hf hfm
  let F := W.indicator f
  have hF (x : Vec d) (hx : x ∉ W) : F x = 0 := indicator_of_notMem hx f
  have hF₂ : MemLp F p volume := (memLp_indicator_iff_restrict hW.measurableSet).mpr hf
  let : IsFiniteMeasure (volumeOn W) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hWfin⟩
  have hfI : IntegrableOn f W := hf.integrable hp₁
  have hFi : Integrable F := hfI.integrable_indicator hW.measurableSet
  have hFm : (∫ x, F x) = 0 := by
    change (∫ x, W.indicator f x) = 0
    rw [integral_indicator hW.measurableSet]
    exact hfm
  let f₁ := overlapSplitLeft U θ F
  let f₂ := overlapSplitRight U V θ F
  obtain ⟨hs₁, hs₂, hs, hm₁, hm₂⟩ :=
    overlapSplit_properties hU.measurableSet hV.measurableSet hθi hFi hθm
      (fun _ hx => image_eq_zero_of_notMem_tsupport fun hy => hx (hθs hy)) hF hFm
  have hL₁ : MemLp f₁ p volume := (hF₂.indicator hU.measurableSet).sub (hθ₂.const_smul _)
  have hL₂ : MemLp f₂ p volume := (hF₂.indicator (hV.measurableSet.diff hU.measurableSet)).add
    (hθ₂.const_smul _)
  obtain ⟨u, huA, hu, hbound₁, hval₁⟩ := hsolve₁ (hL₁.restrict U)
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hs₁).trans hm₁)
  obtain ⟨v, hvA, hv, hbound₂, hval₂⟩ := hsolve₂ (hL₂.restrict V)
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hs₂).trans hm₂)
  choose u₀ hu₀ huval hgu' using fun i =>
    exists_zeroExtend_supported hW hU subset_union_left (u i) (huA i)
  choose v₀ hv₀ hvval hgv' using fun i =>
    exists_zeroExtend_supported hW hV subset_union_right (v i) (hvA i)
  let w (i : Fin d) := u₀ i + v₀ i
  have hgu (i j : Fin d) : (fun x => (u₀ i).grad x j) = U.indicator (fun x => (u i).grad x j) := by
    rw [hgu' i]
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hgv (i j : Fin d) : (fun x => (v₀ i).grad x j) = V.indicator (fun x => (v i).grad x j) := by
    rw [hgv' i]
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h₁⟩ := hu₀ i
    obtain ⟨h₂⟩ := hv₀ i
    exact ⟨addSupportedSmoothApproximation h₁ h₂⟩
  · have hu' := (ae_restrict_iff' hU.measurableSet).mp hu
    have hv' := (ae_restrict_iff' hV.measurableSet).mp hv
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [hu', hv'] with x hxu hxv hx
    have heU : ∑ i, (u₀ i).grad x i = f₁ x := by
      have he (i : Fin d) : (u₀ i).grad x i = U.indicator (fun y => (u i).grad y i) x :=
        congrFun (hgu i i) x
      simp_rw [he]
      by_cases hh : x ∈ U
      · simpa only [indicator_of_mem hh] using hxu hh
      · simp only [indicator_of_notMem hh, Finset.sum_const_zero]
        exact (hs₁ x hh).symm
    have heV : ∑ i, (v₀ i).grad x i = f₂ x := by
      have he (i : Fin d) : (v₀ i).grad x i = V.indicator (fun y => (v i).grad y i) x :=
        congrFun (hgv i i) x
      simp_rw [he]
      by_cases hh : x ∈ V
      · simpa only [indicator_of_mem hh] using hxv hh
      · simp only [indicator_of_notMem hh, Finset.sum_const_zero]
        exact (hs₂ x hh).symm
    calc
      ∑ i, (w i).grad x i = f₁ x + f₂ x := by simp only [w, W1pFunction.add_grad, Pi.add_apply, Finset.sum_add_distrib, heU, heV]
      _ = f x := (congrFun hs x).trans (indicator_of_mem hx f)
  · intro i j
    have hgu' : eLpNorm (fun x => (u₀ i).grad x j) p (volumeOn W) =
        eLpNorm (fun x => (u i).grad x j) p (volumeOn U) := by
      rw [hgu, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, volumeOn,
        Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr subset_union_left]
    have hgv' : eLpNorm (fun x => (v₀ i).grad x j) p (volumeOn W) =
        eLpNorm (fun x => (v i).grad x j) p (volumeOn V) := by
      rw [hgv, eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet, volumeOn,
        Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr subset_union_right]
    have hSplit := eLpNorm_overlapSplit_le hU.measurableSet hV.measurableSet
      hp₁ hFi hF₂ (θ := θ)
    have hFscale : eLpNorm F p volume = eLpNorm f p (volumeOn W) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet
    simp only [w, W1pFunction.add_grad, Pi.add_apply]
    calc
      _ ≤ eLpNorm (fun x => (u₀ i).grad x j) p (volumeOn W) +
          eLpNorm (fun x => (v₀ i).grad x j) p (volumeOn W) :=
        eLpNorm_add_le hp₁
      _ ≤ C₁ * eLpNorm f₁ p (volumeOn U) + C₂ * eLpNorm f₂ p (volumeOn V) := by
        rw [hgu', hgv']
        exact add_le_add (hbound₁ i j) (hbound₂ i j)
      _ ≤ (C₁ + C₂) * C * eLpNorm f p (volumeOn W) := by
        rw [eLpNorm_indicator_eq_of_support hU.measurableSet hs₁ p,
          eLpNorm_indicator_eq_of_support hV.measurableSet hs₂ p, ← hFscale, add_mul, add_mul]
        exact add_le_add ((mul_le_mul_right hSplit.1 C₁).trans_eq (by ring))
          ((mul_le_mul_right hSplit.2 C₂).trans_eq (by ring))

  · intro i
    let : IsFiniteMeasure (volumeOn U) :=
      ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hUfin⟩
    have hfVal : MemLp f r (volumeOn W) := hf.mono_exponent hrp
    have hFVal : MemLp F r volume := (memLp_indicator_iff_restrict hW.measurableSet).mpr hfVal
    have hSplit := eLpNorm_overlapSplit_le hU.measurableSet hV.measurableSet
      hr₁ hFi hFVal (θ := θ)
    have hnu : eLpNorm (u₀ i) r (volumeOn W) = eLpNorm (u i) r (volumeOn U) := by
      rw [huval i, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, volumeOn,
        Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr subset_union_left]
    have hnv : eLpNorm (v₀ i) r (volumeOn W) = eLpNorm (v i) r (volumeOn V) := by
      rw [hvval i, eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet, volumeOn,
        Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr subset_union_right]
    change eLpNorm (⇑(u₀ i) + ⇑(v₀ i)) r (volumeOn W) ≤ _
    calc
      _ ≤ eLpNorm (u₀ i) r (volumeOn W) + eLpNorm (v₀ i) r (volumeOn W) :=
        eLpNorm_add_le hr₁
      _ ≤ B₁ * eLpNorm f₁ r (volumeOn U) + B₂ * eLpNorm f₂ r (volumeOn V) := by
        rw [hnu, hnv]
        exact add_le_add (hval₁ i) (hval₂ i)
      _ ≤ (B₁ + B₂) * B * eLpNorm f r (volumeOn W) := by
        rw [eLpNorm_indicator_eq_of_support hU.measurableSet hs₁ r,
          eLpNorm_indicator_eq_of_support hV.measurableSet hs₂ r,
          ← eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet, add_mul, add_mul]
        exact add_le_add ((mul_le_mul_right hSplit.1 B₁).trans_eq (by ring))
          ((mul_le_mul_right hSplit.2 B₂).trans_eq (by ring))

end IsotropicDrift.Foundations.Bogovskii
