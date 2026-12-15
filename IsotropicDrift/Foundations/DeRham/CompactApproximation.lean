/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.RestrictedVolume
import PDEFoundation.Sobolev.Trace.Density.Glue
import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Simultaneous L¹ and L² approximation of compact data

The estimate of the skew potentials for smooth data extends to stopping-cube data by a fixed
smooth cutoff followed by (L^2) approximation. The fixed finite support
also controls the (L^1) error.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Approximate a compact (L^2) datum by smooth compact data with the
same uniform-error scale in (L^1) and (L^2). -/
theorem exists_smooth_approx_eLpNorm_one_two {d : ℕ} {f : Vec d → ℝ}
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ g : Vec d → ℝ, HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
          eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal ε ∧
          eLpNorm (f - g) 1 volume ≤ C * ENNReal.ofReal ε := by
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ :=
    TraceLane.exists_cutoff_near_compact hfc isOpen_univ (subset_univ _)
  obtain ⟨B, hB⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  let A := max B 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let K := tsupport f ∪ tsupport χ
  have hK : IsCompact K := hfc.union hχc
  let C := (volume K) ^ ((1 : ℝ) / 2)
  have hC : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨u, -, hu, hab⟩ := hf.exist_eLpNorm_sub_le
    (by simp : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (div_pos hε hA)
  let g := fun x => χ x * u x
  have hGeq : f - g = fun x => χ x * (f x - u x) := by
    funext x
    change f x - χ x * u x = χ x * (f x - u x)
    by_cases hx : x ∈ tsupport f
    · simp only [(hχ1 x hx).self_of_nhds, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_sub, mul_neg]
  have h2 : eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal ε := by
    have hmeas : AEStronglyMeasurable (f - g) volume :=
      hf.aestronglyMeasurable.sub (hχ.mul hu).continuous.aestronglyMeasurable
    have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
      (g := f - u) (c := A) (ae_of_all _ fun x => by
        rw [hGeq]
        change ‖χ x * (f x - u x)‖ ≤ A * ‖f x - u x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (norm_nonneg _)) 2
    refine hb.trans ((mul_le_mul_right hab _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hA.le, mul_div_cancel₀ _ hA.ne']
  have hsupp : Function.support (f - g) ⊆ K := by
    intro x hx
    by_contra h
    apply hx
    change f x - χ x * u x = 0
    have hf0 := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun h' => h (Or.inl h'))
    have hχ0 := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from fun h' => h (Or.inr h'))
    rw [hf0, hχ0, zero_mul, sub_self]
  have hMeas : AEStronglyMeasurable (f - g) volume :=
    hf.aestronglyMeasurable.sub (hχ.mul hu).continuous.aestronglyMeasurable
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 2)
    (by norm_num) (hMeas.restrict (s := K))
  rw [eLpNorm_restrict_eq_of_support_subset hMeas hsupp, eLpNorm_restrict_eq_of_support_subset hMeas hsupp,
    Measure.restrict_apply_univ] at hb
  norm_num at hb
  have h1 : eLpNorm (f - g) 1 volume ≤ C * ENNReal.ofReal ε := by
    refine hb.trans ?_
    rw [mul_comm C]
    exact mul_le_mul_left h2 _
  exact ⟨g, hχc.mul_right, hχ.mul hu, h2, h1⟩

end IsotropicDrift.Foundations.DeRham
