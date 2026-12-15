/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.SobolevConstant
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev

/-!
# Using the exterior Sobolev input on the repair domains

The estimate e.rep.sob (Section 13) is an explicit external
input. Zero extension and the vanishing of the gradient on the removed
cores give its additive, multiplicative, and capacitary uses in the paper.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Truncation

/-- Restrict e.rep.sob to zero-extended tests whose gradients already vanish
on the exterior part removed from the right-hand side. -/
theorem exterior_sobolev_for_zero_extension {d : ℕ} (hd : 3 ≤ d)
    {U K E Z : Set (Vec d)} (hU : IsOpen U) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hEU : E ⊆ U \ K) (hZE : Z ⊆ E) {Λ : ℝ}
    (hSob : ∀ w : H1Function (univ : Set (Vec d)),
      (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
        Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal)
    (w : H10Function U)
    (hgrad : ∀ᵐ x ∂volumeOn ((U \ K) \ E), w.grad x = 0) :
    (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Z)).toReal ≤
      Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn E)).toReal := by
  classical
  let w₀ := w.zeroExtend isOpen_univ hU (subset_univ _)
  have hw₀ : w₀.toFun = U.indicator w.toFun :=
    H10Function.zeroExtend_toFun isOpen_univ hU (subset_univ _) w
  have hg₀ : w₀.grad = U.indicator w.grad :=
    H10Function.zeroExtend_grad isOpen_univ hU (subset_univ _) w
  have hZUk : Z ⊆ U \ K := hZE.trans hEU
  have he₀ : w.toFun =ᵐ[volumeOn Z] w₀.toFun := by
    have hz : ∀ᵐ x ∂volumeOn Z, x ∈ U :=
      ae_mono (Measure.restrict_mono_set volume (hZUk.trans sdiff_subset))
        (ae_restrict_mem hU.measurableSet)
    filter_upwards [hz] with x hx
    rw [hw₀, indicator_of_mem hx]
  have hwLp : MemLp w.toFun (sobolevTwoStar d) (volumeOn U) :=
    memLp_iff.mpr ((eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top w.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top))
  have h₀Lp : MemLp w₀.toFun (sobolevTwoStar d) (volumeOn Kᶜ) := by
    rw [hw₀]
    exact ((memLp_indicator_iff_restrict hU.measurableSet).mpr hwLp).mono_measure Measure.restrict_le_self
  have hnorm : (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Z)).toReal ≤
      (eLpNorm w₀.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal := by
    rw [eLpNorm_congr_ae he₀]
    exact ENNReal.toReal_mono h₀Lp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume fun _ hx => (hZUk hx).2))
  have hgrad' : ∀ᵐ x ∂volume, x ∈ (U \ K) \ E → w.grad x = 0 :=
    (ae_restrict_iff' ((hU.measurableSet.diff hK).diff hE)).mp hgrad
  have hg : (fun x => vecEuclideanNorm (w₀.grad x)) =ᵐ[volumeOn Kᶜ]
      E.indicator (fun x => vecEuclideanNorm (w.grad x)) := by
    filter_upwards [ae_restrict_mem hK.compl, ae_restrict_of_ae hgrad'] with x hk ha
    rw [hg₀]
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem (hEU hxE).1, indicator_of_mem hxE]
    · rw [indicator_of_notMem hxE]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, ha ⟨⟨hxU, hk⟩, hxE⟩, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      · rw [indicator_of_notMem hxU, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hs := hSob w₀.toH1Function
  have hEK : E ⊆ Kᶜ := fun _ hx => (hEU hx).2
  rw [eLpNorm_congr_ae hg, eLpNorm_indicator_eq_eLpNorm_restrict hE,
    Measure.restrict_restrict hE, inter_eq_self_of_subset_left hEK] at hs
  exact hnorm.trans hs

/-- The multiplicative-test Sobolev bound in Section 13, follows
from e.rep.sob because its test has zero gradient a.e. on every hole. -/
theorem exterior_sobolev_for_constant_hole_test {d m : ℕ} (hd : 3 ≤ d)
    {W K : Set (Vec d)} (hW : IsOpen W) (hK : MeasurableSet K)
    (H : Fin m → Set (Vec d)) (hH : ∀ j, IsCompact (H j)) {Λ : ℝ}
    (hSob : ∀ w : H1Function (univ : Set (Vec d)),
      (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
        Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal)
    (w : H10Function W) (hw : IsConstantNearHoles W H w.toFun) :
    let E := exterior W H \ K
    (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn E)).toReal ≤
      Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn E)).toReal := by
  let E := exterior W H \ K
  have hU : MeasurableSet (⋃ j, H j) := MeasurableSet.iUnion fun j => (hH j).measurableSet
  have hE : MeasurableSet E := (hW.measurableSet.diff hU).diff hK
  have hEU : E ⊆ W \ K := fun _ hx => ⟨hx.1.1, hx.2⟩
  apply exterior_sobolev_for_zero_extension hd hW hK hE hEU (subset_rfl : E ⊆ E) hSob w
  have hzero (j : Fin m) : ∀ᵐ x ∂volumeOn (H j), w.grad x = 0 := by
    obtain ⟨V, hV, hHV, hVW, c, hconst⟩ := hw j
    apply ae_mono (Measure.restrict_mono_set volume hHV)
    have hlevel := ae_mono (Measure.restrict_mono_set volume hVW)
      (SobolevAdapt.grad_ae_zero_on_level_set hW w.toH1Function c)
    filter_upwards [hlevel, hconst] with x hx hc
    exact hx hc
  have hsub : (W \ K) \ E ⊆ ⋃ j, H j := by
    intro x hx
    by_contra hn
    exact hx.2 ⟨⟨hx.1.1, hn⟩, hx.1.2⟩
  exact ae_mono (Measure.restrict_mono_set volume hsub) ((ae_restrict_iUnion_iff _ _).mpr hzero)

end IsotropicDrift.Foundations.UnitCore
