/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Finite overlap of the cubes `W' = x_W + (7/4) H □₀` (Section 11)

* `stage3_overlap_integral`: `Σ_k ∫_{W'_k} g ≤ m ∫_U g` for `g ≥ 0` when every point lies in at
  most `m` of the sets `W'_k ⊆ U`.
* `stage3_card_cubes_le`: the cubes of side `7H/4` centred at `c + H k` cover a point at most
  `2^d` times.
-/

public section

open MeasureTheory Set PDE
open scoped Classical
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **Finite overlap**: `Σ_k ∫_{W_k} g ≤ m ∫_U g`. -/
theorem stage3_overlap_integral {ι : Type*} (s : Finset ι) {U : Set (Vec d)}
    (W : ι → Set (Vec d)) (hW : ∀ k ∈ s, MeasurableSet (W k)) (hWU : ∀ k ∈ s, W k ⊆ U)
    {g : Vec d → ℝ} (hg : IntegrableOn g U) (hg0 : ∀ x, 0 ≤ g x) {m : ℕ}
    (hm : ∀ y, (s.filter fun k => y ∈ W k).card ≤ m) :
    ∑ k ∈ s, ∫ x in W k, g x ≤ m * ∫ x in U, g x := by
  classical
  have h1 : ∀ k ∈ s, ∫ x in W k, g x = ∫ x in U, (W k).indicator g x := by
    intro k hk
    rw [integral_indicator (hW k hk), Measure.restrict_restrict (hW k hk),
      inter_eq_left.mpr (hWU k hk)]
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ fun k hk => hg.indicator (hW k hk)]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hg.const_mul _)
    (ae_of_all _ fun x => ?_)
  · exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun y _ => hg0 y) x
  · have : ∑ k ∈ s, (W k).indicator g x = (s.filter fun k => x ∈ W k).card * g x := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun k => x ∈ W k)]
      rw [Finset.sum_eq_zero (s := s.filter fun k => ¬ x ∈ W k) fun k hk =>
        indicator_of_notMem (Finset.mem_filter.mp hk).2 _, add_zero,
        Finset.sum_congr rfl fun k hk => indicator_of_mem (Finset.mem_filter.mp hk).2 _]
      simp
    show ∑ k ∈ s, (W k).indicator g x ≤ m * g x
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm x) (hg0 x)

/-- The cubes `x_W + (7/4) H □₀`, `x_W = c + H k`, cover a point at most `2^d` times. -/
theorem stage3_card_cubes_le {H : ℝ} (hH : 0 < H) (c y : Vec d) (s : Finset (Fin d → ℤ)) :
    (s.filter fun k => y ∈ cube (c + H • latticePoint k) (7 / 4 * H)).card ≤ 2 ^ d := by
  classical
  have hsub : (s.filter fun k => y ∈ cube (c + H • latticePoint k) (7 / 4 * H)) ⊆
      Fintype.piFinset fun i => ({⌊(y i - c i) / H - 0.875⌋ + 1, ⌊(y i - c i) / H - 0.875⌋ + 2} :
        Finset ℤ) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [Fintype.mem_piFinset]
    intro i
    have h := UpdateCompetitor.cmp_mem_cube.mp hk' i
    have he : y i - (c + H • latticePoint k) i = (y i - c i) - H * (k i : ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint]
      ring
    rw [he] at h
    obtain ⟨h1, h2⟩ := abs_lt.mp h
    set a := (y i - c i) / H with ha
    have haH : a * H = y i - c i := div_mul_cancel₀ _ hH.ne'
    have hlo : a - 0.875 < (k i : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hH.le
      nlinarith only [h2, haH]
    have hhi : (k i : ℝ) < a + 0.875 := by
      refine lt_of_mul_lt_mul_right ?_ hH.le
      nlinarith only [h1, haH]
    have hf1 := Int.floor_le (a - 0.875)
    have hf2 := Int.lt_floor_add_one (a - 0.875)
    have h3 : ⌊a - 0.875⌋ < k i := Int.floor_lt.mpr hlo
    have h4 : k i < ⌊a - 0.875⌋ + 3 := by
      have : (k i : ℝ) < (⌊a - 0.875⌋ : ℝ) + 3 := by linarith only [hhi, hf2]
      exact_mod_cast this
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ 2 fun i _ => Finset.card_le_two).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]

end IsotropicDrift.UpdateStage3
