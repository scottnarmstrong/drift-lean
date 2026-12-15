/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.SobolevConstant
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.Coercivity
import IsotropicDrift.Foundations.Truncation.LevelSet
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Upper bounds from exterior energy tests

This applies the dyadic iteration to the signed compressed logarithm.
The final level test gives an almost-everywhere bound on the entire
exterior; continuity upgrades it to a pointwise bound.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

private theorem critical_inv {d : ℕ} (hd : 3 ≤ d) :
    1 / (sobolevTwoStar d : ℝ≥0∞).toReal = ((d : ℝ) - 2) / (2 * d) := by
  rw [ENNReal.coe_toReal, one_div, inv_sobolevTwoStar hd, NNReal.coe_inv, NNReal.coe_ofNat]
  have h : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  field_simp

/-- The exterior cutoff resulting from the Sobolev and energy inequalities
for admissible upper truncations. -/
theorem le_cutoff_of_exterior_tests {d m : ℕ} (hd : 3 ≤ d)
    {U Z : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hUB : Bornology.IsBounded U) (hExt : IsOpen (exterior U H))
    (hZ : MeasurableSet Z) (hZE : Z ⊆ exterior U H)
    {a : Vec d → Mat d} {c lam B Λ D : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (ha : AEMeasurable a (volume.restrict U))
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ v,
      c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hellZ : ∀ᵐ x ∂volume.restrict Z, ∀ v,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v,
      vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v)
    (hSob : ∀ w : H10Function U, IsConstantNearHoles U H w.toFun →
      (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
        Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Z)).toReal)
    {f : Vec d → ℝ} (hf : ContinuousOn f (exterior U H))
    (hTest : ∀ k ≥ 0, ∃ w : H10Function U, IsConstantNearHoles U H w.toFun ∧
      EqOn w.toFun (fun x => max (f x - k) 0) (exterior U H) ∧
      (eLpNorm (fun x => formMagnitude (symmPart (a x)) (w.grad x)) 2 (volume.restrict U)).toReal ≤
        D * ((volume.restrict Z) {x | k < f x}).toReal ^ (((d : ℝ) - 1) / (2 * d))) :
    ∀ x ∈ exterior U H, f x ≤
      (2 : ℝ) ^ ((d : ℝ) - 1) * (Λ * (Real.sqrt lam)⁻¹ * D) *
        (volume Z).toReal ^ (1 / (2 * (d : ℝ))) := by
  let μ := volume.restrict U
  let ν := volume.restrict Z
  let ξ := volume.restrict (exterior U H)
  have hνξ : ν ≤ ξ := Measure.restrict_mono_set _ hZE
  have hξμ : ξ ≤ μ := Measure.restrict_mono_set _ sdiff_subset
  have hνμ := hνξ.trans hξμ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUB.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hνμ
  have hfm : AEMeasurable f ν :=
    (hf.aemeasurable hExt.measurableSet).mono_measure hνξ
  let N : ℝ → ℝ := fun k => (ν {x | k < f x}).toReal
  let V := (volume Z).toReal
  let Γ := Λ * (Real.sqrt lam)⁻¹ * D
  have hg : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hΓ : 0 ≤ Γ := mul_nonneg (mul_nonneg hΛ hg) hD
  have hN : ∀ k, 0 ≤ N k := fun _ => ENNReal.toReal_nonneg
  have hmono : Antitone N := fun _ _ h => ENNReal.toReal_mono (measure_lt_top ν _).ne
    (measure_mono fun _ hx => h.trans_lt hx)
  have hNV : N 0 ≤ V := by
    have he : ν univ = volume Z := Measure.restrict_apply_univ Z
    rw [show V = (ν univ).toReal from congrArg ENNReal.toReal he.symm]
    exact ENNReal.toReal_mono (measure_lt_top ν univ).ne (measure_mono (subset_univ _))
  have hW (w : H10Function U) :
      MemLp (fun x => formMagnitude (symmPart (a x)) (w.grad x)) 2 μ := by
    let g := w.toH1Function.gradMemL2
    exact memLp_formMagnitude hB ha
      (aemeasurable_pi_iff.2 fun i => (g i).aemeasurable).aestronglyMeasurable
      g.memLp_vecEuclideanNorm (hbound.mono fun _ hx => hx _)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (sobolevTwoStar d : ℝ≥0∞) ≠ 0 := by
    have h := critical_inv hd
    intro hz
    rw [hz, ENNReal.toReal_zero, div_zero] at h
    exact (div_pos (by linarith only [hd']) (by positivity)).ne' h.symm
  have hrec (v k : ℝ) (hv : 0 ≤ v) (hvk : v < k) :
      (k - v) * N k ^ (((d : ℝ) - 2) / (2 * d)) ≤
        Γ * N v ^ (((d : ℝ) - 1) / (2 * d)) := by
    obtain ⟨w, hconst, hw, hen⟩ := hTest v hv
    have hwLp : MemLp w.toFun (sobolevTwoStar d) ν :=
      ((eLpNorm_mono_measure _ hνμ).trans
        (eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w)).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          w.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top)
    let S : Set (Vec d) := {x | k < f x}
    have hS : NullMeasurableSet S ν := nullMeasurableSet_lt aemeasurable_const hfm
    have hlo : ∀ᵐ x ∂ν.restrict S, k - v ≤ w.toFun x := by
      filter_upwards [ae_restrict_mem₀ hS, ae_restrict_of_ae
        ((ae_restrict_mem hZ).mono (fun _ hx => hZE hx))] with x hx hxE
      rw [hw hxE]
      exact (sub_le_sub_right (show k < f x from hx).le _).trans (le_max_left _ _)
    have hlow := const_mul_measure_rpow_le_toReal_eLpNorm hp ENNReal.coe_ne_top
      hwLp (sub_nonneg.mpr hvk.le) hlo
    rw [critical_inv hd] at hlow
    have hgrad := toReal_grad_norm_le_of_coercive hνμ hlam
      (w.toH1Function.gradMemL2.memLp_vecEuclideanNorm.mono_measure hνμ) (hW w) hellZ
    refine hlow.trans ((hSob w hconst).trans ?_)
    exact ((mul_le_mul_of_nonneg_left hgrad hΛ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen hg) hΛ)).trans_eq (by
        dsimp only [Γ]
        ring)
  let K := (2 : ℝ) ^ ((d : ℝ) - 1) * Γ * V ^ (1 / (2 * (d : ℝ)))
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΓ)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hupper : ∀ᵐ x ∂ξ, f x ≤ K := by
    apply ae_le_of_forall_gt
    intro k hk
    have hk₀ := hK.trans hk.le
    have hzero := levelSet_eq_zero_above_cutoff hd hN hmono hNV hΓ
      (show 0 + K < k by rwa [zero_add]) (fun v w hv hvw _ => hrec v w hv hvw)
    obtain ⟨w, -, hval, hen⟩ := hTest k hk₀
    have hr : 0 < ((d : ℝ) - 1) / (2 * d) :=
      div_pos (by linarith only [hd']) (by positivity)
    change _ ≤ D * N k ^ (((d : ℝ) - 1) / (2 * d)) at hen
    rw [hzero, Real.zero_rpow hr.ne', mul_zero] at hen
    have hw0 := ae_eq_zero_of_weighted_norm_zero hd w hc hell (hW w)
      (le_antisymm hen ENNReal.toReal_nonneg)
    filter_upwards [ae_mono hξμ hw0, ae_restrict_mem hExt.measurableSet] with x hx hxE
    have he : max (f x - k) 0 = 0 := (hval hxE).symm.trans hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq he)
  have hz : (fun x => max (f x - K) 0) =ᵐ[ξ] (fun _ => 0) :=
    hupper.mono fun _ hx => max_eq_right (sub_nonpos.mpr hx)
  have hc : ContinuousOn (fun x => max (f x - K) 0) (exterior U H) :=
    (LipschitzWith.id.max_const (0 : ℝ)).continuous.comp_continuousOn (hf.sub continuousOn_const)
  have heq := Measure.eqOn_open_of_ae_eq hz hExt hc continuousOn_const
  exact fun x hx => sub_nonpos.mp ((le_max_left _ _).trans_eq (heq hx))

end IsotropicDrift.Foundations.Truncation
