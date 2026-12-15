/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Data.Fintype.Pi

/-!
# Volume-normalized averages over odd lattice blocks

The unit-cell decomposition in Section 15. The boundary faces have
zero volume, so open unit cubes suffice.
-/

public section

namespace IsotropicDrift.CoverProb

open Function MeasureTheory Set DriftLimit
open scoped ENNReal

private theorem abs_lt_half_of_tile (q : ℕ) {i : Fin (2 * q + 1)} {x c : ℝ}
    (hx : c + ((i : ℕ) : ℝ) - q - 1 / 2 < x ∧
      x < c + ((i : ℕ) : ℝ) - q + 1 / 2) :
    c - ((2 * q + 1 : ℕ) : ℝ) / 2 < x ∧ x < c + ((2 * q + 1 : ℕ) : ℝ) / 2 := by
  have hi : (i : ℕ) ≤ 2 * q := by omega
  have hi' : ((i : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hi
  have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  push_cast
  exact ⟨by linarith only [hx.1, hi₀], by linarith only [hx.2, hi']⟩

/-- The average over an odd, integer-centred cube is the average of its unit-cell
integrals. In Section 15 the odd side length is a power of three. -/
theorem cube_average_eq_unit_sum {d : ℕ} (z : Fin d → ℤ) (q : ℕ) (f : PDE.Vec d → ℝ)
    (hf : IntegrableOn f (cube (latticePoint z) ((2 * q + 1 : ℕ) : ℝ))) :
    (⨍ x in cube (latticePoint z) ((2 * q + 1 : ℕ) : ℝ), f x) =
      (∑ j : Fin d → Fin (2 * q + 1), ∫ x in cube (latticePoint (tileCenter z 0 q j)) 1, f x) /
        ((2 * q + 1 : ℕ) : ℝ) ^ d := by
  let N := 2 * q + 1
  let U := cube (latticePoint z) (N : ℝ)
  let V := fun j : Fin d → Fin N => cube (latticePoint (tileCenter z 0 q j)) 1
  have hcent (j : Fin d → Fin N) (i : Fin d) :
      latticePoint (tileCenter z 0 q j) i = (z i : ℝ) + ((j i : ℕ) : ℝ) - q := by
    simp only [latticePoint, tileCenter, pow_zero, mul_one, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  have hVU (j : Fin d → Fin N) : V j ⊆ U := by
    intro x hx i hi
    have h := hx i hi
    change _ - (1 : ℝ) / 2 < x i ∧ x i < _ + (1 : ℝ) / 2 at h
    rw [hcent] at h
    exact abs_lt_half_of_tile q h
  have hd : Pairwise (Disjoint on V) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, hk⟩ : ∃ k, (i k : ℕ) ≠ (j k : ℕ) := by
      by_contra! h
      exact hij (funext fun k => Fin.ext (h k))
    have hi := hxi k (mem_univ _)
    have hj := hxj k (mem_univ _)
    change latticePoint (tileCenter z 0 q i) k - (1 : ℝ) / 2 < x k ∧
      x k < latticePoint (tileCenter z 0 q i) k + 1 / 2 at hi
    change latticePoint (tileCenter z 0 q j) k - (1 : ℝ) / 2 < x k ∧
      x k < latticePoint (tileCenter z 0 q j) k + 1 / 2 at hj
    rw [hcent] at hi hj
    rcases lt_or_gt_of_ne hk with hl | hl
    · have hh : ((i k : ℕ) : ℝ) + 1 ≤ ((j k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith only [hh, hi.2, hj.1]
    · have hh : ((j k : ℕ) : ℝ) + 1 ≤ ((i k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith only [hh, hj.2, hi.1]
  have heq : U =ᵐ[volume] ⋃ j, V j := by
    refine Filter.EventuallyLE.antisymm ?_ (Filter.Eventually.of_forall (iUnion_subset hVU))
    have h : U ≤ᵐ[volume] ⋃ j, V j := by
      simpa only [N, U, V, pow_zero, mul_one] using cube_ae_le_tiles z 0 q
    filter_upwards [h] with x hx
    exact hx
  have hint (j : Fin d → Fin N) : IntegrableOn f (V j) := hf.mono_set (hVU j)
  have hvol : volume.real U = (N : ℝ) ^ d := by
    rw [Measure.real, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  change (⨍ x in U, f x) = (∑ j, ∫ x in V j, f x) / (N : ℝ) ^ d
  rw [setAverage_eq, hvol, setIntegral_congr_set heq,
    integral_iUnion_fintype (fun j => (isOpen_cube (latticePoint (tileCenter z 0 q j)) 1).measurableSet)
      hd hint, smul_eq_mul, div_eq_inv_mul]

end IsotropicDrift.CoverProb
