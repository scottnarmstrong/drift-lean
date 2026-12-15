/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.Comparison
public import PDEFoundation.PDE.HarmonicWeylRepresentative
import IsotropicDrift.Foundations.GradientCore.HarmonicErrorPower
import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Harmonic comparison on unobstructed balls -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda Truncation

variable {d : ℕ}

private theorem square_density_integrable {U : Set (Vec d)} {p : Vec d → Vec d}
    (hp : MemVectorL2On U p) : IntegrableOn (fun x => vecNormSq (p x)) U := by
  change Integrable _ (volume.restrict U)
  simpa only [vecEuclideanNorm_sq, volumeOn] using hp.memLp_vecEuclideanNorm.integrable_sq

private theorem vector_indicator_memL2 {U K : Set (Vec d)} (hK : MeasurableSet K)
    {p : Vec d → Vec d} (hp : MemVectorL2On U p) :
    MemVectorL2On U (vecIndicator K p) := by
  intro i
  convert (hp i).indicator hK using 1
  ext x
  classical
  by_cases hx : x ∈ K
  · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
  · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx]
    rfl

private theorem weighted_density_integrable {U : Set (Vec d)}
    {a : Vec d → Mat d} {B c : ℝ} (hc : 0 < c)
    (ham : AEStronglyMeasurable a (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, ∀ ξ,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ B * vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ,
      c * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ))
    {p : Vec d → Vec d} (hp : MemVectorL2On U p) :
    IntegrableOn (fun x => vecDot (p x) (matVecMul (symmPart (a x)) (p x))) U := by
  have hameas : AEMeasurable a (volume.restrict U) := by
    change AEMeasurable (fun x (i j : Fin d) => a x i j) (volume.restrict U)
    exact aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ham).aemeasurable
  have hpm : AEStronglyMeasurable p (volume.restrict U) :=
    (aemeasurable_pi_iff.2 fun i => (hp i).aemeasurable).aestronglyMeasurable
  have hW := memLp_formMagnitude (le_max_right B 0) hameas hpm hp.memLp_vecEuclideanNorm
    (hB.mono fun x hx => (hx _).trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (vecEuclideanNorm_nonneg _)))
  apply hW.integrable_sq.congr
  filter_upwards [hell] with x hx
  exact Real.sq_sqrt ((mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx _))

private theorem ball_subset_ball (x : Vec d) {r s : ℝ} (h : r ≤ s) :
    eBall x r ⊆ eBall x s := fun _ hz => hz.trans_le h

private theorem restriction_norm_le {K Z : Set (Vec d)} (hK : MeasurableSet K) (hZ : MeasurableSet Z)
    (x : Vec d) {r : ℝ} (hr : 0 < r) (hcover : eBall x r \ K ⊆ Z)
    {p : Vec d → Vec d} (hp : MemVectorL2On (eBall x r) p) :
    (vecAvgLpNorm 2 (eBall x r) (vecIndicator Kᶜ p)).toReal ≤
      (vecAvgLpNorm 2 (eBall x r) (vecIndicator Z p)).toReal := by
  let U := eBall x r
  apply ENNReal.toReal_mono
  · exact ((vector_indicator_memL2 hZ hp).memLp_vecEuclideanNorm.smul_measure
      (ENNReal.inv_ne_top.mpr (volume_eBall_pos x hr).ne')).eLpNorm_ne_top
  · apply eLpNorm_mono_ae
      ((vector_indicator_memL2 hK.compl hp).memLp_vecEuclideanNorm.aestronglyMeasurable.smul_measure _)
    have hm := ae_restrict_mem (μ := volume) (isOpen_eBall x r).measurableSet
    filter_upwards [Measure.ae_smul_measure hm (c := (volume U)⁻¹)] with y hy
    classical
    by_cases hyK : y ∈ Kᶜ
    · simp only [vecIndicator, ite_eq_left hyK, ite_eq_left (hcover ⟨hy, hyK⟩), le_refl]
    · rw [vecIndicator, ite_eq_right hyK,
        vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0), norm_zero,
        Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact vecEuclideanNorm_nonneg _

/-- The normalized harmonic comparison of Section 8.
The local instance of p.harmonic (Section 8) supplies a smooth harmonic
representative and its actual gradient. The fractional-volume bound is used
in the numerical form of the packing estimate at Section 8. -/
theorem harmonic_comparison_of_volume (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ Cᵦ : ℝ, 0 ≤ Cᵦ ∧
    ∀ (K Z : Set (Vec d)) (a : Vec d → Mat d) (x : Vec d) (s cEff η ρ v ω : ℝ),
      MeasurableSet K → MeasurableSet Z → 0 < s → 0 ≤ cEff → 0 ≤ η → 1 ≤ ρ → 0 ≤ v →
      0 ≤ ω → ω ≤ 1 → ω ≤ η ^ d + (45 / 4 * ρ⁻¹) ^ d + v →
      IsNearIdentityOff cEff (eBall x (4 * s)) K a →
      eBall x (4 * s) \ K ⊆ Z →
      (∀ᵐ y ∂volume.restrict (eBall x (4 * s)), y ∈ Z → ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
      ∀ h : H1Function (eBall x (4 * s)),
        let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
        let e := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Z h.grad)).toReal
        (∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
          let W := eBall x (1.55 * s)
          ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
          (∀ y ∈ W, euclideanCoordLaplacian g y = 0) ∧
          (∀ y ∈ W, Dg y = fun i => euclideanCoordDeriv i g y) ∧
          AEStronglyMeasurable Dg (volume.restrict W) ∧
          (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg y) ≤ Cₕ * N) ∧
          Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun y =>
            Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) y +
            K.indicator (fun z => vecDot (h.grad z)
              (matVecMul (symmPart (a z)) (h.grad z))) y)) ≤
            Cₕ * (2 * cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * N) →
        ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
          let W := eBall x (1.55 * s)
          let L := vecIndicator Kᶜ Dg
          ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
          (∀ y ∈ W, euclideanCoordLaplacian g y = 0) ∧
          (∀ y ∈ W, Dg y = fun i => euclideanCoordDeriv i g y) ∧
          AEStronglyMeasurable L (volume.restrict (eBall x (6 * s / 5))) ∧
          (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e) ∧
          Real.sqrt (integralAverage (eBall x (6 * s / 5))
            (fun y => vecNormSq (vecIndicator Z h.grad y - L y))) ≤
              Cᵦ * (cEff + η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) +
                v ^ (1 / (4 * d) : ℝ)) * e := by
  let Q : ℝ := 2 * (29 / 24 : ℝ) ^ d
  refine ⟨Real.sqrt Q * Cₕ * 2, by dsimp [Q]; positivity, ?_⟩
  intro K Z a x s cEff η ρ v ω hK hZ hs hcEff hη hρ hv hω hω₁ hfrac ha hcover hz h
  dsimp only
  intro hh
  obtain ⟨g, Dg, hg, hlap, hderiv, hgm, hsup, herr⟩ := hh
  let U := eBall x (4 * s)
  let B := eBall x (1.45 * s)
  let b := eBall x (6 * s / 5)
  let N := (vecAvgLpNorm 2 U (vecIndicator Kᶜ h.grad)).toReal
  let e := (vecAvgLpNorm 2 U (vecIndicator Z h.grad)).toReal
  let L := vecIndicator Kᶜ Dg
  have hBU : B ⊆ U := ball_subset_ball x (by linarith only [hs])
  have hbB : b ⊆ B := ball_subset_ball x (by linarith only [hs])
  have hBsup : B ⊆ eBall x (1.51 * s) := ball_subset_ball x (by linarith only [hs])
  have hBW : B ⊆ eBall x (1.55 * s) := ball_subset_ball x (by linarith only [hs])
  have hμBU := Measure.restrict_mono hBU (le_rfl (a := (volume : Measure (Vec d))))
  have hgrad : MemVectorL2On B h.grad := fun i => (h.gradMemL2 i).mono_measure hμBU
  have hn : N ≤ e := restriction_norm_le hK hZ x (by positivity) hcover h.gradMemL2
  have hD : MemVectorL2On B Dg := by
    let : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x (by positivity)).lt_top⟩
    intro i
    have hm := hgm.mono_measure (Measure.restrict_mono hBW le_rfl)
    apply MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hm) (Cₕ * N)
    filter_upwards [ae_restrict_mem (isOpen_eBall x (1.45 * s)).measurableSet] with y hy
    exact (abs_apply_le_vecEuclideanNorm (Dg y) i).trans (hsup y (hBsup hy))
  have hL₂ := vector_indicator_memL2 hK.compl hD
  have hf₂ := vector_indicator_memL2 hZ hgrad
  have hdiff : MemVectorL2On B (fun y => vecIndicator Z h.grad y - L y) :=
    fun i => (hf₂ i).sub (hL₂ i)
  have hdiff' : MemVectorL2On B (fun y => h.grad y - Dg y) :=
    fun i => (hgrad i).sub (hD i)
  obtain ⟨ham, ⟨M, hM⟩, ⟨c, hc, hcoer⟩, _⟩ := ha
  have hcoerB := hcoer.filter_mono (ae_mono hμBU)
  have ha₀ := hcoerB.mono fun y hy => (mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hy (h.grad y))
  have hzB := (hz.filter_mono (ae_mono hμBU)).mono fun y hy hyZ => hy hyZ (h.grad y)
  have hw := weighted_density_integrable hc (ham.mono_measure hμBU)
    (hM.filter_mono (ae_mono hμBU)) hcoerB hgrad
  have hcompare := harmonic_comparison_mean_sq K Z h.grad Dg a x hs
    (fun _ hy => hcover ⟨hBU hy.1, hy.2⟩) ha₀ hzB (square_density_integrable hdiff)
    (((square_density_integrable hdiff').indicator hK.compl).add (hw.indicator hK))
  refine ⟨g, Dg, hg, hlap, hderiv,
    (aemeasurable_pi_iff.2 fun i => (hL₂ i).aemeasurable).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hbB le_rfl), ?_, ?_⟩
  · intro y hy
    classical
    change vecEuclideanNorm (vecIndicator Kᶜ Dg y) ≤ Cₕ * e
    by_cases hyK : y ∈ Kᶜ
    · rw [vecIndicator, ite_eq_left hyK]
      exact (hsup y (hBsup (hbB hy))).trans (mul_le_mul_of_nonneg_left hn hCₕ)
    · rw [vecIndicator, ite_eq_right hyK, (vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0))]
      positivity
  · have hpow := harmonic_error_power_le hd hω hω₁ hη hρ hv hfrac
    let T : ℝ := η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ)
    have hm : 2 * cEff + ω ^ min (1 / 4 : ℝ) (1 / d) ≤ 2 * (cEff + T) := by
      change ω ^ min (1 / 4 : ℝ) (1 / d) ≤ 2 * T at hpow
      linarith only [hpow]
    have hT : 0 ≤ T :=
      add_nonneg (add_nonneg (Real.rpow_nonneg hη _) (Real.rpow_nonneg
        (inv_nonneg.mpr (zero_le_one.trans hρ)) _)) (Real.rpow_nonneg hv _)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    calc
      _ ≤ Real.sqrt Q * Real.sqrt (integralAverage B (fun y =>
          Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) y +
          K.indicator (fun z => vecDot (h.grad z)
            (matVecMul (symmPart (a z)) (h.grad z))) y)) := by
        rw [← Real.sqrt_mul hQ]
        exact Real.sqrt_le_sqrt hcompare
      _ ≤ Real.sqrt Q * (Cₕ * (2 * cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * N) :=
        mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt Q * (Cₕ * (2 * (cEff + T)) * e) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hm hCₕ) hn ENNReal.toReal_nonneg
            (mul_nonneg hCₕ (mul_nonneg (by norm_num) (add_nonneg hcEff hT)))) (Real.sqrt_nonneg _)
      _ = _ := by dsimp [T]; ring

end IsotropicDrift.Foundations.GradientCore

end
