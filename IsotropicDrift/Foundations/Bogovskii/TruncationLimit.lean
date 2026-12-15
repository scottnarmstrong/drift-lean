/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.TruncationWeight
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Removing the time cutoff on smooth data

The omitted short time integral is differentiated on the source
density. The complementary dilation stays bounded by two.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem affineAverage_split_time {d : ℕ} {a : ℝ → ℝ}
    (ha : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    affineAverage (Ioc 0 1) a f θ =
      affineAverage (Ioc 0 ε) a f θ + affineAverage (Ioc ε 1) a f θ := by
  have he : (Ioc (0 : ℝ) ε).indicator a + (Ioc ε 1).indicator a = (Ioc 0 1).indicator a := by
    change (fun s => (Ioc (0 : ℝ) ε).indicator a s + (Ioc ε 1).indicator a s) = _
    rw [← indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hε hε₁]
  funext x
  have hRepl (s : ℝ) : (Ioc 0 1).indicator a s * (∫ z, affineDensity f θ s x z) =
      (Ioc 0 ε).indicator a s * (∫ z, affineDensity f θ s x z) +
        (Ioc ε 1).indicator a s * (∫ z, affineDensity f θ s x z) := by
    rw [← he, Pi.add_apply, add_mul]
  rw [affineAverage_eq_timeIndicator measurableSet_Ioc Subset.rfl,
    affineAverage_eq_timeIndicator (T := Ioc 0 ε) measurableSet_Ioc (Ioc_subset_Ioc_right hε₁),
    affineAverage_eq_timeIndicator (T := Ioc ε 1) measurableSet_Ioc (Ioc_subset_Ioc_left hε)]
  simp only [affineAverage, Pi.add_apply, hRepl]
  have hInt (T : Set ℝ) (hT : MeasurableSet T) :
      IntegrableOn (fun s => T.indicator a s * ∫ z, affineDensity f θ s x z) (Ioc 0 1) := by
    let b := T.indicator a
    have hb : Measurable b := ha.indicator hT
    have hbi : IntegrableOn b (Ioc 0 1) := hai.indicator hT
    have h₁ : IntegrableOn (fun s => b s * ∫ z, affineDensity f θ s x z) (Ioc 0 (1 / 2)) := by
      have h : IntegrableOn (fun s => b s * ∫ z, affineDensity θ f (1 - s) x z) (Ioc 0 (1 / 2)) :=
        integrableOn_affineDensity_slices_of_lowerBound hb (hbi.mono_set (Ioc_subset_Ioc_right (by norm_num)))
          (measurable_const.sub measurable_id) measurableSet_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
          (fun s hs => by change (1 / 2 : ℝ) ≤ 1 - s; linarith only [hs.2]) hθ.continuous.measurable
          (hθ.continuous.integrable_of_hasCompactSupport hθc) hf hfc x
      refine h.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [integral_affineDensity_swap f θ x ⟨hs.1, hs.2.trans_lt (by norm_num)⟩]
    have h₂ : IntegrableOn (fun s => b s * ∫ z, affineDensity f θ s x z) (Ioc (1 / 2) 1) :=
      integrableOn_affineDensity_slices_of_lowerBound hb (hbi.mono_set (Ioc_subset_Ioc_left (by norm_num)))
        measurable_id measurableSet_Ioc (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hs => hs.1.le)
        hf.continuous.measurable (hf.continuous.integrable_of_hasCompactSupport hfc) hθ hθc x
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact h₁.union h₂
  exact integral_add (hInt _ measurableSet_Ioc) (hInt _ measurableSet_Ioc)

/-- The differentiated cutoff averages converge pointwise to the
derivative of the full affine average for compact smooth data. -/
theorem tendsto_classicalGradient_affineAverage_timeTruncation {d : ℕ}
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1)
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (x : Vec d) (i : Fin d) :
    Tendsto (fun ε => classicalGradient (affineAverage (Ioc ε 1) a f θ) x i) (𝓝[>] 0)
      (𝓝 (classicalGradient (affineAverage (Ioc 0 1) a f θ) x i)) := by
  have haI := integrableOn_timeWeight measurableSet_Ioc Subset.rfl ha ha₁
  let g : Vec d → ℝ := fun y => classicalGradient f y i
  have hg : Continuous g :=
    (continuous_apply i).comp (PDE.ContDiff.continuous_classicalGradient (hf.of_le (by simp)))
  have hgc : HasCompactSupport g := hfc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  let B := (2 : ℝ) ^ (d + 1) * ((∫ y, ‖θ y‖) * M)
  have hbd {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 2) :
      |classicalGradient (affineAverage (Ioc 0 ε) a f θ) x i| ≤ ε * B := by
    have hsub : Ioc (0 : ℝ) ε ⊆ Ioc 0 (1 / 2) := Ioc_subset_Ioc_right he
    rw [classicalGradient_affineAverage_of_le_half ha
      (haI.mono_set (hsub.trans (Ioc_subset_Ioc_right (by norm_num)))) measurableSet_Ioc
      hsub hf hfc hθ.continuous.measurable hθi]
    let F (s : ℝ) := a s * (1 - s)⁻¹ * ∫ z, affineDensity θ g (1 - s) x z
    have hPoint (s : ℝ) (hs : s ∈ Ioc 0 ε) : |F s| ≤ B := by
      have hs₀ : 0 < 1 - s := by linarith only [(hsub hs).2]
      have hInv : (1 - s)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hs₀).mpr (by linarith only [(hsub hs).2])
      have hInv₀ : 0 ≤ (1 - s)⁻¹ := inv_nonneg.mpr hs₀.le
      have hCoeff : |a s * (1 - s)⁻¹ * ((1 - s) ^ d)⁻¹| ≤ (2 : ℝ) ^ (d + 1) := by
        rw [abs_mul, abs_mul, ← inv_pow, abs_of_nonneg hInv₀,
          abs_of_nonneg (pow_nonneg hInv₀ _), pow_succ]
        have ha' := ha₁ s ((hsub.trans (Ioc_subset_Ioc_right (by norm_num))) hs)
        calc
          _ ≤ (1 * 2) * 2 ^ d := mul_le_mul
            (mul_le_mul ha' hInv hInv₀ zero_le_one) (pow_le_pow_left₀ hInv₀ hInv _)
            (by positivity) (by positivity)
          _ = _ := by ring
      have hJ (z : Vec d) :
          ‖θ z * g (z + (1 - s)⁻¹ • (x - z))‖ ≤ ‖θ z‖ * M := by rw [norm_mul]; gcongr; exact hM _
      have hJm : AEStronglyMeasurable (fun z => θ z * g (z + (1 - s)⁻¹ • (x - z))) volume := by
        have hθc := hθ.continuous
        fun_prop
      have hJi := hθi.norm.mul_const M |>.mono' hJm (ae_of_all _ hJ)
      have hJnorm : |∫ z, θ z * g (z + (1 - s)⁻¹ • (x - z))| ≤ (∫ y, ‖θ y‖) * M := by
        rw [← Real.norm_eq_abs, ← integral_mul_const]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono hJi.norm (hθi.norm.mul_const M) hJ)
      dsimp only [F, affineDensity]
      rw [integral_const_mul, ← mul_assoc, abs_mul]
      exact mul_le_mul hCoeff hJnorm (abs_nonneg _) (by positivity)
    have hInt : IntegrableOn F (Ioc 0 ε) := by
      have hga : ContDiff ℝ (⊤ : ℕ∞) g := (hf.fderiv_right (by simp)).clm_apply
        (contDiff_const (c := basisVec i))
      have hma : Measurable (fun s : ℝ => a s * (1 - s)⁻¹) :=
        ha.mul ((measurable_const.sub measurable_id).inv)
      have hia : IntegrableOn (fun s : ℝ => a s * (1 - s)⁻¹) (Ioc 0 ε) := by
        refine (haI.mono_set (hsub.trans (Ioc_subset_Ioc_right (by norm_num)))).mul_bdd
          ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) (c := 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hp : 0 < 1 - s := by linarith only [(hsub hs).2]
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
        exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [(hsub hs).2])
      exact integrableOn_affineDensity_slices_of_lowerBound hma hia (measurable_const.sub measurable_id)
        measurableSet_Ioc (by norm_num : (0 : ℝ) < 1 / 2) (fun s hs => by change (1 / 2 : ℝ) ≤ 1 - s; linarith only [(hsub hs).2])
        hθ.continuous.measurable hθi hga hgc x
    change |∫ s in Ioc (0 : ℝ) ε, F s| ≤ _
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) ε, |F s| := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm F
      _ ≤ ∫ _ in Ioc (0 : ℝ) ε, B :=
        setIntegral_mono_on hInt.abs (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hPoint
      _ = _ := by rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
                       ENNReal.toReal_ofReal hε.le, smul_eq_mul]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < min (1 / 2) (δ / (B + 1)) := by
    apply Ioo_mem_nhdsGT
    exact lt_min (by norm_num) (div_pos hδ (by dsimp only [B]; positivity))
  filter_upwards [hmem] with ε he
  have he₂ : ε ≤ 1 / 2 := he.2.le.trans (min_le_left _ _)
  have hCut : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc ε 1) a f θ) := by
    rw [affineAverage_eq_timeIndicator measurableSet_Ioc (Ioc_subset_Ioc_left he.1.le)]
    exact contDiff_affineAverage_Ioc (ha.indicator measurableSet_Ioc)
      (haI.indicator measurableSet_Ioc) hf hfc hθ hθc
  have hSmall : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 ε) a f θ) :=
    contDiff_affineAverage_of_le_half ha (haI.mono_set (Ioc_subset_Ioc_right (by linarith)))
      measurableSet_Ioc (Ioc_subset_Ioc_right he₂) hf hfc hθ.continuous.measurable hθi
  have hSplit := affineAverage_split_time ha haI hf hfc hθ hθc he.1.le (by linarith)
  rw [Real.dist_eq, hSplit]
  simp only [classicalGradient_apply, fderiv_add (hSmall.differentiable (by simp) x)
    (hCut.differentiable (by simp) x), add_apply, sub_add_eq_sub_sub_swap, sub_self, zero_sub, abs_neg]
  have hb := hbd he.1 he₂
  have hLt : ε * (B + 1) < δ := (lt_div_iff₀ (by dsimp only [B]; positivity)).mp
    (he.2.trans_le (min_le_right _ _))
  exact hb.trans_lt (by linarith only [hLt, he.1])

end IsotropicDrift.Foundations.Bogovskii
