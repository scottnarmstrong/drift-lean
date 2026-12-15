/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.UpdateCells.Cover
public import PDEFoundation.Ambient.EuclideanNorm

/-!
# `p.install`(iv): the `L̲^{p'}` norm of one radial term over `Q₀`

For a term `a 1_{cube z₀ S}(y) |y - c|^{2-d}` the norm over a set `U` of positive finite volume,
normalized by `|U|`, is at most `|U|^{-1/p'} |cube z₀ S|^{1/p'} a C S^{2-d}`: the norm over `U`
is at most that over the whole space, which is carried by the cube, and over the cube the
polar-integration estimate `exists_avgLpNorm_radial_two_sub_d_cube` applies
(Section 13, proof of `(iv)`, `‖|·-c|^{2-d}‖_{L^{p'}(B_{3R}(c))} = C R^{3/2}`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The radial term. -/
@[expose] noncomputable def instAsmTerm (z₀ c : Vec d) (S a : ℝ) (y : Vec d) : ℝ :=
  a * (cube z₀ S).indicator (fun y => vecEuclideanNorm (y - c) ^ (2 - (d : ℝ))) y

theorem instAsmTerm_measurable (z₀ c : Vec d) (S a : ℝ) : Measurable (instAsmTerm z₀ c S a) := by
  unfold instAsmTerm
  refine Measurable.const_mul ?_ _
  refine Measurable.indicator ?_ ?_
  · exact (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)).measurable.pow_const _
  · exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo : IsOpen (cube z₀ S)).measurableSet

theorem instAsmTerm_nonneg (z₀ c : Vec d) (S : ℝ) {a : ℝ} (ha : 0 ≤ a) (y : Vec d) :
    0 ≤ instAsmTerm z₀ c S a y := by
  unfold instAsmTerm
  refine mul_nonneg ha (indicator_nonneg (fun z _ => ?_) y)
  exact Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _

/-- **One radial term.** -/
theorem instAsm_term_bound {pp : ℝ≥0∞} {Crad : ℝ}
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm pp (cube y R) (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    (z₀ c : Vec d) {S a : ℝ} (hS : 0 < S) (ha : 0 ≤ a) (U : Set (Vec d))
    (hUt : volume U ≠ ⊤) :
    eLpNorm (instAsmTerm z₀ c S a) pp ((volume U)⁻¹ • volume.restrict U) ≤
      (volume U)⁻¹ ^ (1 / pp).toReal * volume (cube z₀ S) ^ (1 / pp).toReal *
        ENNReal.ofReal (a * (Crad * S ^ (2 - (d : ℝ)))) := by
  set s : ℝ := (1 / pp).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hcube0 : volume (cube z₀ S) ≠ 0 := by
    rw [UpdateCells.volume_cube_le _ hS.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hS d)).ne'
  have hcubet : volume (cube z₀ S) ≠ ⊤ := by
    rw [UpdateCells.volume_cube_le _ hS.le]
    exact ENNReal.ofReal_ne_top
  have hmeas := (instAsmTerm_measurable z₀ c S a).aestronglyMeasurable (μ := volume)
  have hsupp : (instAsmTerm z₀ c S a).support ⊆ cube z₀ S := by
    intro y hy
    by_contra h
    apply hy
    simp only [instAsmTerm, indicator_of_notMem h, mul_zero]
  -- the normalization
  have h1 : eLpNorm (instAsmTerm z₀ c S a) pp ((volume U)⁻¹ • volume.restrict U) =
      (volume U)⁻¹ ^ s * eLpNorm (instAsmTerm z₀ c S a) pp (volume.restrict U) := by
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hUt)]
    rfl
  have h2 : eLpNorm (instAsmTerm z₀ c S a) pp (volume.restrict U) ≤
      eLpNorm (instAsmTerm z₀ c S a) pp (volume.restrict (cube z₀ S)) := by
    rw [eLpNorm_restrict_eq_of_support_subset hmeas hsupp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h3 : eLpNorm (instAsmTerm z₀ c S a) pp (volume.restrict (cube z₀ S)) =
      volume (cube z₀ S) ^ s * avgLpNorm pp (cube z₀ S) (instAsmTerm z₀ c S a) := by
    unfold avgLpNorm
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hcubet)]
    change _ = _ * ((volume (cube z₀ S))⁻¹ ^ s • _)
    rw [smul_eq_mul, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hs0,
      ENNReal.mul_inv_cancel hcube0 hcubet, ENNReal.one_rpow, one_mul]
  have h4 : avgLpNorm pp (cube z₀ S) (instAsmTerm z₀ c S a) ≤
      ENNReal.ofReal (a * (Crad * S ^ (2 - (d : ℝ)))) := by
    have hrad' := hrad z₀ c S hS
    have hle : avgLpNorm pp (cube z₀ S) (instAsmTerm z₀ c S a) ≤
        ENNReal.ofReal a * avgLpNorm pp (cube z₀ S)
          (fun z => vecEuclideanNorm (z - c) ^ (2 - (d : ℝ))) := by
      unfold avgLpNorm
      have hpt : ∀ y, ‖instAsmTerm z₀ c S a y‖ ≤
          (a • fun z => vecEuclideanNorm (z - c) ^ (2 - (d : ℝ))) y := by
        intro y
        rw [Real.norm_of_nonneg (instAsmTerm_nonneg z₀ c S ha y)]
        simp only [instAsmTerm, Pi.smul_apply, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ ha
        exact indicator_le_self' (fun z _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) y
      refine (eLpNorm_mono_real (instAsmTerm_measurable z₀ c S a).aestronglyMeasurable hpt).trans ?_
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha]
    refine hle.trans ?_
    rw [ENNReal.ofReal_mul ha]
    exact mul_le_mul' le_rfl hrad'
  calc eLpNorm (instAsmTerm z₀ c S a) pp ((volume U)⁻¹ • volume.restrict U)
      = (volume U)⁻¹ ^ s * eLpNorm (instAsmTerm z₀ c S a) pp (volume.restrict U) := h1
    _ ≤ (volume U)⁻¹ ^ s * (volume (cube z₀ S) ^ s * ENNReal.ofReal (a * (Crad * S ^ (2 - (d : ℝ))))) := by
        refine mul_le_mul' le_rfl (h2.trans ?_)
        rw [h3]
        exact mul_le_mul' le_rfl h4
    _ = _ := by rw [mul_assoc]

/-- A finite sum of radial terms with the same cube. -/
theorem instAsm_terms_bound {pp : ℝ≥0∞} (hpp1 : 1 ≤ pp) {Crad : ℝ} (hC : 0 ≤ Crad)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm pp (cube y R) (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    {ι : Type*} (s : Finset ι) (z₀ : Vec d) (c : ι → Vec d) (a : ι → ℝ) {S : ℝ} (hS : 0 < S)
    (ha : ∀ i, 0 ≤ a i) (U : Set (Vec d)) (hUt : volume U ≠ ⊤) :
    eLpNorm (fun y => ∑ i ∈ s, instAsmTerm z₀ (c i) S (a i) y) pp
        ((volume U)⁻¹ • volume.restrict U) ≤
      (volume U)⁻¹ ^ (1 / pp).toReal * volume (cube z₀ S) ^ (1 / pp).toReal *
        ENNReal.ofReal ((∑ i ∈ s, a i) * (Crad * S ^ (2 - (d : ℝ)))) := by
  classical
  have hsum : (fun y => ∑ i ∈ s, instAsmTerm z₀ (c i) S (a i) y) =
      ∑ i ∈ s, instAsmTerm z₀ (c i) S (a i) := by
    funext y
    simp only [Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_le hpp1).trans ?_
  have h := fun i (_ : i ∈ s) => instAsm_term_bound (pp := pp) hrad z₀ (c i) hS (ha i) U hUt
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [Finset.sum_mul]
  · intro i _
    exact mul_nonneg (ha i) (mul_nonneg hC (Real.rpow_nonneg hS.le _))

end IsotropicDrift.Construction

end
