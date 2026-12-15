/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Ambient.EuclideanNorm
import IsotropicDrift.Foundations.GeomTopo.RadialPowerLp
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The volume-normalized radial tail on a cube in Section 12 -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem radial_exponents (hd : 3 ≤ d) :
    let p : ℝ := 2 * d / (2 * d - 1)
    1 ≤ p ∧ (d : ℝ) / p = d - 1 / 2 := by
  intro p
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith only [hd']
  refine ⟨(le_div_iff₀ hden).mpr (by linarith only [hd']), ?_⟩
  unfold p
  field_simp

/-- The polar-integration estimate in the paper, uniform in the singularity's
position relative to the cube. -/
theorem exists_avgLpNorm_radial_two_sub_d_cube (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (C * R ^ (2 - (d : ℝ))) := by
  obtain ⟨C, hC, hball⟩ := Foundations.exists_eLpNorm_radial_two_sub_d (d := d) (by omega)
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  intro y x R hR
  let p : ℝ := 2 * d / (2 * d - 1)
  let t : ℝ := 2 - (d : ℝ)
  let Q := cube y R
  let B := euclideanBall x R
  let μ : Measure (Vec d) := volume.restrict Q
  let f (z : Vec d) := vecEuclideanNorm (z - x) ^ t
  let g := B.indicator f
  let c : ℝ := R ^ t
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := (radial_exponents hd).1
  have hpd := (radial_exponents hd).2
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hB : MeasurableSet B := (isOpen_euclideanBall x R).measurableSet
  have ht : t ≤ 0 := by dsimp [t]; linarith only [hd']
  have hf : Measurable f := by
    exact (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).measurable.pow_const t
  have hfc : ∀ z, f z ≤ g z + c := by
    intro z
    by_cases hz : z ∈ B
    · rw [show g z = f z from indicator_of_mem hz f]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hR.le _)
    · rw [show g z = 0 from indicator_of_notMem hz f, zero_add]
      exact Real.rpow_le_rpow_of_nonpos hR
        (le_of_not_gt (fun hm => hz ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hm))) ht
  have hQtop : volume Q < ∞ := by
    change volume (cube y R) < ∞
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hvol : volume Q ^ (1 / ENNReal.ofReal p).toReal =
      ENNReal.ofReal (R ^ ((d : ℝ) - 1 / 2)) := by
    change volume (cube y R) ^ _ = _
    rw [DriftLimit.volume_cube, one_div, ENNReal.toReal_inv, ← one_div,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_natCast_mul,
      mul_one_div, hpd, ENNReal.ofReal_rpow_of_nonneg hR.le (by linarith only [hd'])]
  have hnormg : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * R ^ (3 / 2 : ℝ)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB, show μ = volume.restrict Q from rfl,
      Measure.restrict_restrict hB, ← hball x R hR]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_left)
  have hnormc : eLpNorm (fun _ : Vec d => c) (ENNReal.ofReal p) μ =
      ENNReal.ofReal (R ^ (3 / 2 : ℝ)) := by
    rw [eLpNorm_const' c (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      show μ Set.univ = volume Q by exact Measure.restrict_apply_univ Q,
      one_div, ← ENNReal.toReal_inv, ← one_div, hvol,
      Real.enorm_of_nonneg (Real.rpow_nonneg hR.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← Real.rpow_add hR]
    congr 2
    unfold t
    ring
  have hcost : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((C + 1) * R ^ (3 / 2 : ℝ)) := by
    calc
      _ ≤ eLpNorm (g + fun _ => c) (ENNReal.ofReal p) μ := eLpNorm_mono_real hf.aestronglyMeasurable
        (fun z => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)]; exact hfc z)
      _ ≤ eLpNorm g (ENNReal.ofReal p) μ + eLpNorm (fun _ : Vec d => c) (ENNReal.ofReal p) μ :=
        eLpNorm_add_le hpc
      _ ≤ _ := by
        rw [hnormc, add_mul, one_mul, ENNReal.ofReal_add
          (mul_nonneg hC.le (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hR.le _)]
        exact add_le_add_left hnormg _
  change avgLpNorm (ENNReal.ofReal p) Q f ≤ _
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hQtop.ne, ENNReal.inv_rpow, hvol]
  apply (mul_le_mul_right hcost _).trans_eq
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _)]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)), ← Real.rpow_neg hR.le]
  congr 1
  calc
    _ = (C + 1) * (R ^ (-(d - 1 / 2 : ℝ)) * R ^ (3 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hR]; congr 2; ring

end IsotropicDrift.Construction

end
