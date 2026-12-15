/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.SobolevConstant
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev

/-!
# The Sobolev hypothesis of `l.truncation` with `Λ = C(d)` (Section 14)

"The Sobolev hypothesis holds with `Λ = C`, as the test functions have zero gradient on the fills":
for `w ∈ H¹₀(V)` constant near each (compact) hole `H_j ⊆ V`, the Sobolev inequality on `H¹₀(V)`
and `∇w = 0` a.e. on the holes give
`‖w‖_{L^{2*}(V \ ⋃H_j)} ≤ C_Sob ‖∇w‖_{L²(V \ ⋃H_j)}`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Truncation

/-- **Sobolev hypothesis with a dimensional constant.** -/
theorem sparse_sobolev {d k : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    (H : Fin k → Set (Vec d)) (hH : ∀ j, IsCompact (H j)) (w : H10Function V)
    (hw : IsConstantNearHoles V H w.toFun) :
    (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict (exterior V H))).toReal ≤
      (zeroBoundarySobolevConstantTwo d : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2
          (volume.restrict (exterior V H))).toReal := by
  have hHm : MeasurableSet (⋃ j, H j) := MeasurableSet.iUnion fun j => (hH j).measurableSet
  have hZ : MeasurableSet (exterior V H) := hV.measurableSet.diff hHm
  have hZV : exterior V H ⊆ V := sdiff_subset
  have hzero : ∀ᵐ x ∂volumeOn (V \ exterior V H), w.grad x = 0 := by
    have hzj (j : Fin k) : ∀ᵐ x ∂volumeOn (H j), w.grad x = 0 := by
      obtain ⟨V', hV', hHV, hVV, c, hconst⟩ := hw j
      apply ae_mono (Measure.restrict_mono_set volume hHV)
      have hlevel := ae_mono (Measure.restrict_mono_set volume hVV)
        (IsotropicDrift.Foundations.SobolevAdapt.grad_ae_zero_on_level_set hV w.toH1Function c)
      filter_upwards [hlevel, hconst] with x hx hc
      exact hx hc
    have hsub : V \ exterior V H ⊆ ⋃ j, H j := by
      intro x hx
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    exact ae_mono (Measure.restrict_mono_set volume hsub) ((ae_restrict_iUnion_iff _ _).mpr hzj)
  have hgrad' : ∀ᵐ x ∂volume, x ∈ V \ exterior V H → w.grad x = 0 :=
    (ae_restrict_iff' (hV.measurableSet.diff hZ)).mp hzero
  have hg : (fun x => vecEuclideanNorm (w.grad x)) =ᵐ[volume.restrict V]
      (exterior V H).indicator (fun x => vecEuclideanNorm (w.grad x)) := by
    filter_upwards [ae_restrict_mem hV.measurableSet, ae_restrict_of_ae hgrad'] with x hx ha
    by_cases hxZ : x ∈ exterior V H
    · rw [indicator_of_mem hxZ]
    · rw [indicator_of_notMem hxZ, ha ⟨hx, hxZ⟩, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hS := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w
  have hEq : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict V) =
      eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict (exterior V H)) := by
    rw [eLpNorm_congr_ae hg, eLpNorm_indicator_eq_eLpNorm_restrict hZ, Measure.restrict_restrict hZ,
      inter_eq_self_of_subset_left hZV]
  have hfin : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict V) ≠ ∞ :=
    w.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne
  have hmono : eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict (exterior V H)) ≤
      eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict V) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hZV)
  have hS' : eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict V) ≤
      (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict V) := hS
  have hne : (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
      eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict V) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  have := ENNReal.toReal_mono hne (hmono.trans hS')
  rw [ENNReal.toReal_mul, hEq] at this
  simpa using this

end IsotropicDrift.Construction

end
