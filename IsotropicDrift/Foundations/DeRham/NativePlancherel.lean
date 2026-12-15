/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.FourierEnvelope
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plancherel on the native carrier

In the estimate the classical transforms are defined by Bochner
integrals. The distributional pairing identifies them with the isometric
L² transform whenever both representatives are square-integrable.
-/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap TemperedDistribution ENNReal NNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem eLpNorm_fourier_eq_of_integrable {d : ℕ}
    {f : HilbertVec d → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hF₂ : MemLp (𝓕 f) 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  let F := hf₂.toLp f
  let G := hF₂.toLp (𝓕 f)
  have hpair (g : 𝓢(HilbertVec d, ℂ)) :
      (∫ ξ, g ξ • (𝓕 f) ξ) = ∫ x, (𝓕 g) x • f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (HilbertVec d)) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner g.integrable hf
    have hsym : (innerₗ (HilbertVec d)).flip = innerₗ (HilbertVec d) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact real_inner_comm x y
    rw [hsym] at h
    exact h.symm
  have heq : (𝓕 F : Lp ℂ 2 volume) = G := by
    apply (LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot
        (E := HilbertVec d) (F := ℂ) (μ := volume) (p := 2)))
    change ((𝓕 F : Lp ℂ 2 volume) : 𝓢'(HilbertVec d, ℂ)) =
      (G : 𝓢'(HilbertVec d, ℂ))
    rw [← Lp.fourier_toTemperedDistribution_eq]
    ext g
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    calc
      _ = ∫ x, (𝓕 g) x • f x := by
        apply integral_congr_ae
        filter_upwards [hf₂.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x, g x • (𝓕 f) x := (hpair g).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hF₂.coeFn_toLp] with x hx
        rw [hx]
  have hh := congrArg (fun u : Lp ℂ 2 (volume : Measure (HilbertVec d)) => ‖u‖) heq
  rw [Lp.norm_fourier_eq] at hh
  have hh' := congrArg ENNReal.ofReal hh
  rw [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae hf₂.coeFn_toLp, eLpNorm_congr_ae hF₂.coeFn_toLp] at hh'
  exact hh'.symm

/-- Plancherel for the classical transform of a native (L^1) function
when the two sides have (L^2) representatives. -/
theorem eLpNorm_nativeFourier_eq_of_integrable {d : ℕ}
    {f : Vec d → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hF₂ : MemLp (nativeFourier f) 2 volume) :
    eLpNorm (nativeFourier f) 2 volume = eLpNorm f 2 volume := by
  let L := Internal.toHilbert (d := d)
  let g : HilbertVec d → ℂ := f ∘ L.symm
  have hF : (nativeFourier f) ∘ L.symm = 𝓕 g := by
    funext x
    change (𝓕 g) (L (L.symm x)) = (𝓕 g) x
    rw [L.apply_symm_apply]
  have hG₂ := hf₂.comp_measurePreserving Internal.measurePreserving_toHilbert_symm
  have hFG₂ := hF₂.comp_measurePreserving Internal.measurePreserving_toHilbert_symm
  rw [hF] at hFG₂
  have he := eLpNorm_fourier_eq_of_integrable
    (Internal.measurePreserving_toHilbert_symm.integrable_comp_of_integrable hf) hG₂ hFG₂
  rw [← hF, eLpNorm_comp_measurePreserving hF₂.aestronglyMeasurable
    Internal.measurePreserving_toHilbert_symm, eLpNorm_comp_measurePreserving
    hf₂.aestronglyMeasurable Internal.measurePreserving_toHilbert_symm] at he
  exact he

/-- Fourier transforms of compact smooth native functions are square-integrable. -/
theorem memLp_nativeFourier_two_of_contDiff {d : ℕ} {f : Vec d → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    MemLp (nativeFourier f) 2 volume := by
  let L := Internal.toHilbert (d := d)
  let F : 𝓢(HilbertVec d, ℂ) :=
    (hfc.comp_homeomorph L.symm.toHomeomorph).toSchwartzMap (hf.comp L.symm.contDiff)
  have h : MemLp (𝓕 F : 𝓢(HilbertVec d, ℂ)) 2 volume := (𝓕 F).memLp 2 volume
  exact h.comp_measurePreserving Internal.measurePreserving_toHilbert

/-- The square of the extended L² norm is the quadratic moment. -/
theorem eLpNorm_two_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf)

end IsotropicDrift.Foundations.DeRham
