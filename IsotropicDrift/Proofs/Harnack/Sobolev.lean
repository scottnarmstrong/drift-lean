/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.SobolevAdapt.CompactDensity
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Compact-test Sobolev inequality in the exterior

Step 1(b) of Section 9, using the global part of the extension
specification on the obstacle in the original coordinates.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.SobolevAdapt

variable {d : ℕ}

/-- The exterior Sobolev estimate from the global extension bound and the sandwich
of Section 9. The dimensional constant is uniform in all obstacle data. -/
theorem harnack_exterior_sobolev_of_extension (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ CS : ℝ, 0 ≤ CS ∧
      ∀ (ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ)
        (p : ConstructionParams d), κ.Standing p → ExtSpec κ p ext →
      ∀ n (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ {U E Vext : Set (Vec d)}, IsOpen U → MeasurableSet E →
        E ⊆ U ∩ (obstacleSet Bs)ᶜ → U ∩ (obstacleSet Bs)ᶜ ⊆ U ∩ Vext →
      ∀ f : H1Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
        eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
          ENNReal.ofReal CS * euclideanFieldELpNormOn (U ∩ Vext) 2 f.grad := by
  have hd₂ : (2 : ℝ) < d := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [h]
  obtain ⟨C, hC, hSob⟩ := sobolev_inequality_wholeSpace_and_zeroBoundary d (by omega)
  let A := C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg hC.le (div_nonneg (by linarith only [hd₂]) (by linarith only [hd₂]))
  have hκ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  refine ⟨A * κ.C, mul_nonneg hA hκ, ?_⟩
  intro ext p hp hExt n Bs hBs U E Vext hU hE hEK hKV f hf hfU
  let O := (obstacleSet Bs)ᶜ
  have hO : IsOpen O := isClosed_closure.isOpen_compl
  obtain ⟨approx, _⟩ := exists_supportedSmoothApproximation_in hU hU
    (Subset.rfl : U ⊆ U) hfU hf f (fun x _ hx => image_eq_zero_of_notMem_tsupport hx)
  let f₀ := (f.toH10Function approx).zeroExtendToH1 isOpen_univ hU (subset_univ U)
  let u := f₀.toW1pFunction.restrict hO (subset_univ O)
  have hu : u.toFun = U.indicator f.toFun := rfl
  have hDu : u.grad = U.indicator f.grad := rfl
  have hdata := hExt hp n Bs hBs
  have hq : (2 : ℝ≥0∞) ∈ extExponents d := by
    exact mem_insert 2 _
  obtain ⟨DT, hT, hDT, hgrad, hbound, _⟩ := hdata.2.2.2.2.2.1 2 hq u
  let Tu : W1pFunction (univ : Set (Vec d)) 2 :=
    ⟨ext Bs u, DT, by simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hT, hDT, hgrad⟩
  have hEq : f.toFun =ᵐ[volume.restrict E] Tu.toFun := by
    filter_upwards [ae_restrict_mem hE] with x hx
    change f.toFun x = ext Bs u x
    rw [hdata.1 u x (hEK hx).2]
    rw [hu, indicator_of_mem (hEK hx).1]
  have hWh := (hSob 2 (by norm_num) hd₂).1
  have hWh₂ : eLpNorm Tu.toFun (PDE.sobolevTwoStar d) volume ≤
      ENNReal.ofReal A * vecLpNorm 2 univ DT := by
    rw [PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd]
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [htwo] at hWh
    simpa only [vecLpNorm, Measure.restrict_univ] using hWh Tu
  have hnorm : vecLpNorm 2 O u.grad = vecLpNorm 2 (U ∩ O) f.grad := by
    rw [hDu]
    have he : (fun x => vecEuclideanNorm (U.indicator f.grad x)) =
        U.indicator (fun x => vecEuclideanNorm (f.grad x)) := by
      funext x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    simp only [vecLpNorm, he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
      Measure.restrict_restrict hU.measurableSet]
  calc
    _ = eLpNorm Tu.toFun (PDE.sobolevTwoStar d) (volume.restrict E) := eLpNorm_congr_ae hEq
    _ ≤ eLpNorm Tu.toFun (PDE.sobolevTwoStar d) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ENNReal.ofReal A * vecLpNorm 2 univ DT := hWh₂
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal κ.C * vecLpNorm 2 (U ∩ O) f.grad) := by
      rw [← hnorm]
      exact mul_le_mul_right hbound _
    _ ≤ ENNReal.ofReal (A * κ.C) * euclideanFieldELpNormOn (U ∩ Vext) 2 f.grad := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
      exact mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hKV)) _

end IsotropicDrift.Construction

end
