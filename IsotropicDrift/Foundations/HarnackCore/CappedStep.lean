/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.CutoffPowerEnergy
public import IsotropicDrift.Foundations.HarnackCore.Weight
import IsotropicDrift.Foundations.HarnackCore.CutoffMoments
import IsotropicDrift.Foundations.HarnackCore.EnergySobolev
import IsotropicDrift.Foundations.HarnackCore.RecurrenceAbsorption
import IsotropicDrift.Foundations.HarnackCore.SplitDrift
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The recurrence for the capped power

Combining the energy and drift estimates with weighted Sobolev, as in
Section 9, before taking the cap to infinity.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools RoughDrift Truncation

/-- The estimate `e.harnack.rec` for the capped power in Section 9.
The volume and exterior Sobolev bounds determine the constant before
the coefficients, drift, solution, sublevels and exponent are chosen. -/
theorem exists_capped_recurrence {d : ℕ} (hd : 3 ≤ d) {volBound : ℝ≥0∞} (hVolFin : volBound ≠ ⊤)
    {CS : ℝ} (hCS : 0 ≤ CS) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U E F : Set (Vec d)}, IsOpen U → MeasurableSet E → F ⊆ U → volume U ≤ volBound →
    ∀ (_hSobolev : ∀ f : H10Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
        eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E)) ≤
          ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad)
      (u : H1Function U) {A : Vec d → Mat d} {b : Vec d → Vec d}
      (_hA : AEMeasurable A (volume.restrict U)) (_hb : MemDriftLpOn U b)
      {lam M : ℝ} (_hlam : 0 < lam) (_hlam₁ : lam ≤ 1) (_hM : 0 ≤ M)
      (_hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
      (_hExtEll : ∀ᵐ x ∂volume.restrict F, ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
      (_hbound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v)
      (_hflux : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x))
      (_hsol : ∀ φ : WeakTestFunction U,
        ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0),
    ∀ {a N t : ℝ}, 0 < a → a < N → (∀ᵐ x ∂volume.restrict U, a < u.toFun x) →
      t ≠ 0 → t ≠ 1 →
    ∀ {ηE ηI : ℝ}, 0 ≤ ηE → 0 ≤ ηI →
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ E)) ≤
        ENNReal.ofReal ηE →
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ Eᶜ)) ≤
        ENNReal.ofReal (lam ^ ((1 + harnackKappa d) / 4) * ηI) →
    ∀ {V W : Set (Vec d)}, MeasurableSet V → MeasurableSet W → V ⊆ U → W ⊆ U →
    ∀ {ξ : Vec d → ℝ} {δ : ℝ}, 0 < δ → EucLip δ⁻¹ ξ → (∀ x, ξ x ∈ Icc 0 1) →
      HasCompactSupport ξ → tsupport ξ ⊆ U → EqOn ξ (fun _ => 1) V → EqOn ξ (fun _ => 0) Wᶜ →
      (∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient ξ x = 0) →
      (∀ᵐ x ∂volume.restrict U, classicalGradient ξ x ≠ 0 →
        (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
        (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v)) →
      let μ := weightedMeasure U E lam
      let κ := harnackKappa d
      (∫⁻ x in V, ENNReal.ofReal (testZ t N (u.toFun x) ^ 2) ^ κ ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (C * ((1 + harnackBigM t) / δ ^ 2 + (harnackBigM t * ηE ^ 2) ^ 3 +
          (harnackBigM t * ηI ^ 2) ^ 2)) *
        ∫⁻ x in W, ENNReal.ofReal (testZ t N (u.toFun x) ^ 2) ∂μ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let κ := harnackKappa d
  have hκ : 0 < κ := zero_lt_one.trans (harnackKappa_gt_one (by linarith only [hd']))
  let p := (2 : ℝ≥0∞) ^ (2 * κ)⁻¹ * volBound ^ (1 / (4 * (d : ℝ)))
  have hp : p ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVolFin)
  let SI := (zeroBoundarySobolevConstantTwo d : ℝ)
  let SE := p.toReal * max (CS / Real.sqrt (1 / 2)) SI
  have hSI : 0 ≤ SI := NNReal.coe_nonneg _
  have hSE : 0 ≤ SE := mul_nonneg ENNReal.toReal_nonneg (hSI.trans (le_max_right _ _))
  obtain ⟨C₀, hC₀, habs⟩ := absorb_power_recurrence (CE := SE ^ (4 / 3 : ℝ))
    (Real.rpow_nonneg hSE _) hSI
  let C := max 1 (SE ^ 2 * C₀)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro U E F hU hE hFU hVol hSob u A b hA hb lam M hlam hlam₁ hM hEll hExtEll hbnd hflux hsol
    a N t ha haN hlow ht₀ ht₁ ηE ηI hηE hηI hBE hBI V W hV hW hVU hWU ξ δ hδ hξ hξbounds
    hξc hξU hone hzero hg hExt μ k
  have hfin := ne_top_of_le_ne_top hVolFin hVol
  have hL := inv_nonneg.mpr hδ.le
  have hξb : ∀ x, |ξ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hξbounds x).1]; exact (hξbounds x).2
  obtain ⟨Z, f, hZ, hf, hP, hJ, henergy⟩ := exists_cutoff_power_energy_le hd hU hfin u hA hb hlam hM
    hEll hbnd hflux hsol ha haN hlow ht₀ ht₁ hξ hL hξb hξc hξU hExt
  let X := ∫ x in U, vecDot (f.grad x) (matVecMul (symmPart (A x)) (f.grad x))
  let Y := (eLpNorm Z.toFun 2 (μ.restrict W)).toReal
  have hX : 0 ≤ X := integral_nonneg_of_ae (hEll.mono fun x hx =>
    (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx (f.grad x)))
  have hμU : μ ≤ volume.restrict U := (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).2
  have hZ₂ : MemLp Z.toFun 2 (μ.restrict W) := Z.memL2.mono_measure
    (Measure.restrict_le_self.trans hμU)
  have hξfs : tsupport f.toFun ⊆ U := by
    rw [hf]
    exact tsupport_mul_subset_left.trans hξU
  have hξfc : HasCompactSupport f.toFun := by
    rw [hf]
    exact hξc.mul_right
  obtain ⟨hwS, hoS⟩ := energy_sobolev hd hE hFU hlam hlam₁ A hA hM hbnd hEll hExtEll f hCS
    (hSob f hξfc hξfs)
  have hS : eLpNorm f.toFun (ENNReal.ofReal (2 * κ)) μ ≤ ENNReal.ofReal (SE * Real.sqrt X) := by
    refine hwS.trans ?_
    rw [show SE * Real.sqrt X = p.toReal * (max (CS / Real.sqrt (1 / 2)) SI * Real.sqrt X) by
      dsimp only [SE]; ring, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]
    dsimp only [p, κ]
    gcongr
  have hSI' : eLpNorm f.toFun (ENNReal.ofReal (PDE.sobolevConjugate d 2)) (volume.restrict U) ≤
      ENNReal.ofReal (lam ^ (-(1 / 2 : ℝ)) * (SI * Real.sqrt X)) := by
    rw [← PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd, Real.rpow_neg hlam.le,
      ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
    exact hoS
  have hf₂ : eLpNorm f.toFun 2 μ ≤ ENNReal.ofReal Y := by
    rw [show ENNReal.ofReal Y = eLpNorm Z.toFun 2 (μ.restrict W) from
      ENNReal.ofReal_toReal hZ₂.eLpNorm_ne_top, ← eLpNorm_indicator_eq_eLpNorm_restrict hW]
    apply eLpNorm_mono_ae (f.memL2.mono_measure hμU).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ W
    · rw [hf, indicator_of_mem hx, norm_mul, Real.norm_eq_abs (ξ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hξb x)
    · simp only [hf, hzero hx, zero_mul, norm_zero, indicator_of_notMem hx, le_rfl]
  have hp' := cutoff_error_le Z.memL2 hE hW hWU hξ hL (fun x => (hξbounds x).1) hzero hg hlam hlam₁ hd
  rw [inv_mul_eq_div] at hp'
  have hgb := memLp_fluxMagnitude hlam hA hb.1 hb.2 hEll
  have hJ' := split_drift_sq_le hd hE hlam hlam₁ f.memL2.aestronglyMeasurable
    hgb.aestronglyMeasurable (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hJ hX
    ENNReal.toReal_nonneg hSE hSI hηE hηI hBE hBI hf₂ hS hSI'
  let B := (1 + harnackBigM t) / δ ^ 2 + (harnackBigM t * ηE ^ 2) ^ 3 + (harnackBigM t * ηI ^ 2) ^ 2
  have hm : 0 ≤ harnackBigM t := by unfold harnackBigM; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hXa : X ≤ C₀ * B * Y ^ 2 :=
    habs hX ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm hδ hp' hJ' henergy
  have hinner :
      (∫⁻ x in V, ENNReal.ofReal (testZ t N (u.toFun x) ^ 2) ^ κ ∂μ) ^ (1 / κ) ≤
        eLpNorm f.toFun (ENNReal.ofReal (2 * κ)) μ ^ (2 : ℝ) := by
    have hsub : μ.restrict V ≤ volume.restrict U := Measure.restrict_le_self.trans hμU
    have he : (fun x => f.toFun x) =ᵐ[μ.restrict V] fun x => testZ t N (u.toFun x) := by
      filter_upwards [ae_mono hsub hZ, ae_restrict_mem hV] with x hx hxV
      rw [hf]
      change ξ x * Z.toFun x = _
      rw [hone hxV, one_mul, hx]
    rw [← lintegral_congr_ae (he.mono fun x hx => congrArg (fun z : ℝ => ENNReal.ofReal (z ^ 2) ^ κ) hx),
      lintegral_sq_rpow_eq_eLpNorm_rpow ((f.memL2.mono_measure hsub).aestronglyMeasurable) hκ]
    exact ENNReal.rpow_le_rpow (eLpNorm_mono_measure f.toFun Measure.restrict_le_self) (by norm_num)
  have houter : ENNReal.ofReal (Y ^ 2) = ∫⁻ x in W, ENNReal.ofReal (testZ t N (u.toFun x) ^ 2) ∂μ := by
    refine (ofReal_sq_toReal_eLpNorm_two hZ₂).trans (lintegral_congr_ae ?_)
    have hsub : μ.restrict W ≤ volume.restrict U := Measure.restrict_le_self.trans hμU
    filter_upwards [ae_mono hsub hZ] with x hx
    rw [hx]
  refine hinner.trans ((ENNReal.rpow_le_rpow hS (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hSE (Real.sqrt_nonneg _)) (by norm_num),
    Real.rpow_two, mul_pow, Real.sq_sqrt hX, ← houter, ← ENNReal.ofReal_mul (mul_nonneg
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) hB)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ SE ^ 2 * (C₀ * B * Y ^ 2) := mul_le_mul_of_nonneg_left hXa (sq_nonneg SE)
    _ = (SE ^ 2 * C₀) * B * Y ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end IsotropicDrift.Foundations.HarnackCore

end
