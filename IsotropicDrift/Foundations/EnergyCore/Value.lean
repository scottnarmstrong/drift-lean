/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Construction.ScaleFormulas
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Module

/-!
# The value term of the next-stage excess estimate

The paper, Section 12.
-/

public section

open PDE Matrix Set MeasureTheory
open IsotropicDrift.Construction (matOpNorm)
open scoped ENNReal

namespace IsotropicDrift.Foundations.EnergyCore

variable {d : ℕ}

private theorem opNorm_apply_le_of_unit (A : Mat d) {v : Vec d} (hv : vecEuclideanNorm v ≤ 1) :
    vecEuclideanNorm (A *ᵥ v) ≤ matOpNorm A := by
  refine le_csSup ?_ ?_
  swap
  · exact ⟨v, hv, rfl⟩
  have hset : {u : Vec d | vecEuclideanNorm u ≤ 1} = euclideanClosedBall 0 1 := by
    ext u
    simp only [mem_ofPred_eq, mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero]
  rw [hset]
  have hcont : Continuous (fun u : Vec d => vecEuclideanNorm (A *ᵥ u)) := by
    apply continuous_vecEuclideanNorm.comp
    apply continuous_pi
    intro i
    change Continuous fun u : Vec d => ∑ j, A i j * u j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  exact ((isCompact_euclideanClosedBall 0 (R := 1) zero_le_one).image hcont).bddAbove

private theorem opNorm_change_le {a₀ a₁ a' j' hadd : Mat d} {χ' g : ℝ}
    (h₀ : matOpNorm a₀ ≤ 2) (h' : matOpNorm a' ≤ 2)
    (hupdate : a' = χ' • a₀ - j') (hinstall : a₁ = g • a' - hadd) :
    matOpNorm (a₁ - a₀) ≤ 2 * (|χ' - 1| + matOpNorm j') + 2 * (|g - 1| + matOpNorm hadd) := by
  apply csSup_le
  · exact ⟨_, 0, (vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)).le.trans zero_le_one, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  have he : a₁ - a₀ = (((g - 1) • a' + (χ' - 1) • a₀) - j') - hadd := by
    have hup : a' - a₀ = (χ' - 1) • a₀ - j' := by rw [sub_smul, one_smul, hupdate]; abel
    calc
      a₁ - a₀ = (g - 1) • a' + (a' - a₀) - hadd := by rw [sub_smul, one_smul, hinstall]; abel
      _ = _ := by rw [hup]; abel
  change vecEuclideanNorm ((a₁ - a₀) *ᵥ v) ≤ _
  rw [he, sub_mulVec, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
  have htri (u v : Vec d) : vecEuclideanNorm (u - v) ≤ vecEuclideanNorm u + vecEuclideanNorm v := by
    rw [sub_eq_add_neg, ← vecEuclideanNorm_neg v]
    exact vecEuclideanNorm_add_le _ _
  have hj := opNorm_apply_le_of_unit j' hv
  have hh := opNorm_apply_le_of_unit hadd hv
  have hh0 := (vecEuclideanNorm_nonneg _).trans hh
  have hj0 := (vecEuclideanNorm_nonneg _).trans hj
  have hχ := mul_le_mul_of_nonneg_left ((opNorm_apply_le_of_unit a₀ hv).trans h₀) (abs_nonneg (χ' - 1))
  have hg := mul_le_mul_of_nonneg_left ((opNorm_apply_le_of_unit a' hv).trans h') (abs_nonneg (g - 1))
  calc
    _ ≤ vecEuclideanNorm ((g - 1) • (a' *ᵥ v) + (χ' - 1) • (a₀ *ᵥ v)) +
          vecEuclideanNorm (j' *ᵥ v) + vecEuclideanNorm (hadd *ᵥ v) :=
      (htri _ _).trans (add_le_add (htri _ _) le_rfl)
    _ ≤ _ := by
      have ht := vecEuclideanNorm_add_le ((g - 1) • (a' *ᵥ v)) ((χ' - 1) • (a₀ *ᵥ v))
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul] at ht
      linarith only [ht, hχ, hg, hj, hh, hh0, hj0]

private theorem avgLpNorm_coefficient_change_le_of_bound {Q Dflat : Set (Vec d)} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hQ : volume Q ≠ 0) (hQ' : volume Q ≠ ∞)
    {a₀ a₁ a' j' hadd : Vec d → Mat d} {χ' g : Vec d → ℝ}
    {u : ℝ} (hu : 0 ≤ u)
    (hdata : ∀ᵐ x ∂volume.restrict Q, x ∈ Dflat →
      matOpNorm (a₀ x) ≤ 2 ∧ matOpNorm (a' x) ≤ 2 ∧
      a' x = χ' x • a₀ x - j' x ∧ a₁ x = g x • a' x - hadd x ∧
      |χ' x - 1| + matOpNorm (j' x) ≤ u)
    (hmeas : AEStronglyMeasurable (Dflat.indicator fun x => matOpNorm (a₁ x - a₀ x))
      (volume.restrict Q)) :
    avgLpNorm p Q (Dflat.indicator fun x => matOpNorm (a₁ x - a₀ x)) ≤
      ENNReal.ofReal (2 * u) + 2 *
        avgLpNorm p Q (Dflat.indicator fun x => |g x - 1| + matOpNorm (hadd x)) := by
  let μ : Measure (Vec d) := (volume Q)⁻¹ • volume.restrict Q
  let f := Dflat.indicator fun x => matOpNorm (a₁ x - a₀ x)
  let h := Dflat.indicator fun x => |g x - 1| + matOpNorm (hadd x)
  have hm : μ Set.univ = 1 := by
    change ((volume Q)⁻¹ • volume.restrict Q) Set.univ = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hQ hQ']
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hμ0 : μ ≠ 0 := fun hzero => by simp [hzero] at hm
  have hc : eLpNorm (fun _ : Vec d => 2 * u) p μ = ENNReal.ofReal (2 * u) := by
    rw [eLpNorm_const _ hp0 hμ0, hm, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (by positivity)]
  change eLpNorm f p μ ≤ ENNReal.ofReal (2 * u) + 2 * eLpNorm h p μ
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ 2 * u + 2 * h x := by
    filter_upwards [Measure.ae_smul_measure hdata (volume Q)⁻¹] with x hx
    by_cases hD : x ∈ Dflat
    · have ⟨h₀, h', hup, hins, hχ⟩ := hx hD
      have hnorm := opNorm_change_le h₀ h' hup hins
      have hpos : 0 ≤ matOpNorm (a₁ x - a₀ x) := by
        have h := opNorm_apply_le_of_unit (a₁ x - a₀ x) (v := 0)
          ((vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)).le.trans zero_le_one)
        exact (vecEuclideanNorm_nonneg _).trans h
      simp only [f, h, indicator_of_mem hD, Real.norm_eq_abs, abs_of_nonneg hpos]
      linarith only [hnorm, hχ]
    · simp only [f, h, indicator_of_notMem hD, norm_zero, mul_zero, add_zero]
      positivity
  calc
    _ ≤ eLpNorm ((fun _ : Vec d => 2 * u) + (2 : ℝ) • h) p μ :=
      eLpNorm_mono_ae_real (hmeas.smul_measure _) hbound
    _ ≤ _ := by
      have htriangle := eLpNorm_add_le (f := fun _ : Vec d => 2 * u) (g := (2 : ℝ) • h) (μ := μ) hp
      rw [hc, eLpNorm_const_smul] at htriangle
      simpa only [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using htriangle

/-- The normalized coefficient-change estimate `e.en.value` (Section 12).
The coefficient identities and upper bounds are taken on the exterior `Dflat`. -/
theorem avgLpNorm_coefficient_change_le {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) (hd : 3 ≤ d)
    {Q Dflat : Set (Vec d)} (hQ : volume Q ≠ 0) (hQ' : volume Q ≠ ∞)
    {a₀ a₁ a' j' hadd : Vec d → Mat d} {χ' g : Vec d → ℝ}
    (hdata : ∀ᵐ x ∂volume.restrict Q, x ∈ Dflat →
      matOpNorm (a₀ x) ≤ 2 ∧ matOpNorm (a' x) ≤ 2 ∧
      a' x = χ' x • a₀ x - j' x ∧ a₁ x = g x • a' x - hadd x ∧
      |χ' x - 1| + matOpNorm (j' x) ≤ S.r n ^ (-K.tau α / 2) * S.eps n)
    (hmeas : AEStronglyMeasurable (Dflat.indicator fun x => matOpNorm (a₁ x - a₀ x))
      (volume.restrict Q)) :
    let p' := ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)
    avgLpNorm p' Q (Dflat.indicator fun x => matOpNorm (a₁ x - a₀ x)) ≤
      ENNReal.ofReal (2 * (S.r n ^ (-K.tau α / 2) * S.eps n)) + 2 *
        avgLpNorm p' Q (Dflat.indicator fun x => |g x - 1| + matOpNorm (hadd x)) := by
  have hp : 1 ≤ ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞) := by
    have hden : ((2 * d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * d - 1 ≠ 0 by omega)
    have htop : ((2 * d - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden) (Or.inl htop), one_mul]
    exact_mod_cast Nat.sub_le (2 * d) 1
  have hu : 0 ≤ S.r n ^ (-K.tau α / 2) * S.eps n := by
    unfold ScaleParameters.eps ScaleParameters.r
    positivity
  exact avgLpNorm_coefficient_change_le_of_bound hp hQ hQ' hu hdata hmeas

end IsotropicDrift.Foundations.EnergyCore

end
