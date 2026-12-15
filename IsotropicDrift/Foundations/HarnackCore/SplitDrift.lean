/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import IsotropicDrift.Foundations.HarnackCore.DriftInterpolation
import Mathlib.MeasureTheory.Function.L2Space
import PDEFoundation.Measure.LpPower

/-!
# Splitting the drift error into exterior and interior parts

The norm estimates for (J_E) and (J_I) in Section 9.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- The split drift estimate in Section 9. The constant on the
exterior drift magnitude can include the factor `√2` from its ellipticity bound. -/
theorem split_drift_sq_le {d : ℕ} (hd : 3 ≤ d) {U E : Set (Vec d)} (hE : MeasurableSet E)
    {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    {f g : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) (hg : AEStronglyMeasurable g (volume.restrict U))
    (hg₀ : ∀ᵐ x ∂volume.restrict U, 0 ≤ g x)
    (hJ : MemLp (fun x => |f x| * g x) 2 (volume.restrict U))
    {X Y SE SI ηE ηI : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hSE : 0 ≤ SE) (hSI : 0 ≤ SI)
    (hηE : 0 ≤ ηE) (hηI : 0 ≤ ηI)
    (hEbudget : eLpNorm g (ENNReal.ofReal (2 * d)) (volume.restrict (U ∩ E)) ≤ ENNReal.ofReal ηE)
    (hIbudget : eLpNorm g (ENNReal.ofReal (2 * d)) (volume.restrict (U ∩ Eᶜ)) ≤
      ENNReal.ofReal (lam ^ ((1 + harnackKappa d) / 4) * ηI))
    (h₂ : eLpNorm f 2 (weightedMeasure U E lam) ≤ ENNReal.ofReal Y)
    (hκ : eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) (weightedMeasure U E lam) ≤
      ENNReal.ofReal (SE * Real.sqrt X))
    (hstar : eLpNorm f (ENNReal.ofReal (sobolevConjugate d 2)) (volume.restrict U) ≤
      ENNReal.ofReal (lam ^ (-(1 / 2 : ℝ)) * (SI * Real.sqrt X))) :
    (eLpNorm (fun x => |f x| * g x) 2 (volume.restrict U)).toReal ^ 2 ≤
      SE ^ (4 / 3 : ℝ) * ηE ^ 2 * X ^ (2 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) +
        SI * ηI ^ 2 * X ^ (1 / 2 : ℝ) * Y := by
  let μ := volume.restrict U
  let νE := volume.restrict (U ∩ E)
  let νI := volume.restrict (U ∩ Eᶜ)
  let F := fun x => |f x| * g x
  let G := fun x => g x * f x
  have hνE : νE ≤ μ := Measure.restrict_mono_set _ inter_subset_left
  have hνI : νI ≤ μ := Measure.restrict_mono_set _ inter_subset_left
  have hEW : νE ≤ weightedMeasure U E lam := by
    rw [weightedMeasure_eq U hE]
    exact Measure.le_add_right le_rfl
  have hfam {ν : Measure (Vec d)} (hν : ν ≤ μ) : eLpNorm F 2 ν = eLpNorm G 2 ν := by
    have hEq : F =ᵐ[ν] (fun x => ‖G x‖) := by
      filter_upwards [ae_mono hν hg₀] with x hx
      simp only [F, G, norm_mul, Real.norm_of_nonneg hx, Real.norm_eq_abs, mul_comm]
    rw [eLpNorm_congr_ae hEq, eLpNorm_norm G (hg.mul hf |>.mono_measure hν)]
  have h₂E : eLpNorm f 2 νE ≤ ENNReal.ofReal Y := (eLpNorm_mono_measure _ hEW).trans h₂
  have hκE : eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) νE ≤ ENNReal.ofReal (SE * Real.sqrt X) :=
    (eLpNorm_mono_measure _ hEW).trans hκ
  have h₂I : eLpNorm f 2 νI ≤ ENNReal.ofReal (lam ^ (-(harnackKappa d / 2)) * Y) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
    refine (eLpNorm_mono_measure _ hνI).trans ((eLpNorm_two_volume_le_weighted U hE hlam hlam₁ hd f).trans ?_)
    gcongr
  have he := exterior_drift_product_sq_le (hf.mono_measure hνE) (hg.mono_measure hνE) hd
    hX hY hSE hηE hEbudget h₂E hκE
  have hi := interior_drift_product_sq_le (hf.mono_measure hνI) (hg.mono_measure hνI) hd
    hX hY hSI hηI hlam hIbudget h₂I ((eLpNorm_mono_measure _ hνI).trans hstar)
  have hsplit : νE + νI = μ := by
    dsimp only [νE, νI, μ]
    rw [inter_comm U E, inter_comm U Eᶜ, ← Measure.restrict_restrict hE,
      ← Measure.restrict_restrict hE.compl, Measure.restrict_add_restrict_compl hE]
  have hs : (eLpNorm F 2 μ).toReal ^ 2 =
      (eLpNorm F 2 νE).toReal ^ 2 + (eLpNorm F 2 νI).toReal ^ 2 := by
    rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hJ,
      PDE.toReal_eLpNorm_two_sq_eq_integral_sq (hJ.mono_measure hνE),
      PDE.toReal_eLpNorm_two_sq_eq_integral_sq (hJ.mono_measure hνI)]
    change (∫ x, F x ^ 2 ∂μ) = (∫ x, F x ^ 2 ∂νE) + ∫ x, F x ^ 2 ∂νI
    rw [← hsplit]
    exact integral_add_measure (hJ.mono_measure hνE).integrable_sq
      (hJ.mono_measure hνI).integrable_sq
  have hx₁ : 0 ≤ SE ^ (4 / 3 : ℝ) * ηE ^ 2 * X ^ (2 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) := by positivity
  have hx₂ : 0 ≤ SI * ηI ^ 2 * Real.sqrt X * Y := by positivity
  have hreal {a : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) (hle : a ^ (2 : ℝ) ≤ ENNReal.ofReal b) :
      a.toReal ^ 2 ≤ b := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_ofReal hb] at hh
  rw [hs, hfam hνE, hfam hνI]
  exact add_le_add (hreal hx₁ he) (by rw [← Real.sqrt_eq_rpow]; exact hreal hx₂ hi)

end IsotropicDrift.Foundations.HarnackCore

end
