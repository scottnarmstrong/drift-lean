/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Cover
public import IsotropicDrift.Proofs.UpdateStep7.Pass
import IsotropicDrift.Proofs.Excess.IncrementBound
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-!
# `p.update`, Step 7: covering a cube of side `N r` by grid cubes (Section 11)

A cube `W` of side `N r` is covered, up to a null set, by `(N+1)^d` cubes of the grid `z + r ℤ^d`;
`N r ‖f‖_{L̲^{2d}(W)} ≤ √(N r) · √(N+1) · B` if the plain `L^{2d}` norm of `f` on every grid
cube meeting `W` is at most `B`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

theorem nat_pow_rpow (hd : 0 < d) (N : ℕ) :
    ((((N : ℕ) + 1) ^ d : ℕ) : ℝ≥0∞) ^ (((2 * d : ℕ) : ℝ≥0∞).toReal)⁻¹ =
      ENNReal.ofReal (Real.sqrt ((N : ℝ) + 1)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.toReal_natCast, Nat.cast_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (d : ℝ) * (((2 * d : ℕ) : ℝ))⁻¹ = 1 / 2 by push_cast; field_simp]
  rw [show (((N + 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((N : ℝ) + 1) by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), Real.sqrt_eq_rpow]

/-- **The grid cover bound**: if the plain `L^{2d}` norm of `f` on every grid cube
`Q = z + r k + r □₀` meeting `W = x + N r □₀` is at most `B`, then
`N r ‖f‖_{L̲^{2d}(W)} ≤ √(N r) √(N+1) B`. -/
theorem avg_cube_le_of_grid (hd : 0 < d) {N : ℕ} {r : ℝ} (hr : 0 < r) (x zc : Vec d)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (cube x ((N : ℝ) * r))))
    {B : ℝ≥0∞}
    (hB : ∀ k : Fin d → ℤ, (cube x ((N : ℝ) * r) ∩ cube (zc + r • latticePoint k) r).Nonempty →
      eLpNorm f (2 * d : ℕ) (volume.restrict (cube (zc + r • latticePoint k) r)) ≤ B)
    (hN : 1 ≤ N) :
    ENNReal.ofReal ((N : ℝ) * r) * avgLpNorm (2 * d : ℕ) (cube x ((N : ℝ) * r)) f ≤
      ENNReal.ofReal (Real.sqrt ((N : ℝ) * r)) *
        (ENNReal.ofReal (Real.sqrt ((N : ℝ) + 1)) * B) := by
  classical
  have hNr : 0 < (N : ℝ) * r := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  obtain ⟨K, hcard, hcover⟩ := exists_finset_grid_cover x zc hr N
  have hq0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < 2 * d := by omega
    exact_mod_cast this.ne'
  have hqt : ((2 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set W := cube x ((N : ℝ) * r) with hW
  have hcover' : W ≤ᵐ[volume.restrict W] ⋃ k : K,
      (W ∩ cube (zc + r • latticePoint (k : Fin d → ℤ)) r : Set (Vec d)) :=
    ae_restrict_of_ae hcover
  have hB' : ∀ k : K, eLpNorm f (2 * d : ℕ) ((volume.restrict W).restrict
      (W ∩ cube (zc + r • latticePoint (k : Fin d → ℤ)) r)) ≤ B := by
    intro k
    by_cases hne : (W ∩ cube (zc + r • latticePoint (k : Fin d → ℤ)) r).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, eLpNorm_measure_zero]
      exact zero_le
    rw [Measure.restrict_restrict_of_subset inter_subset_left]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_right)).trans
      (hB _ hne)
  have h := eLpNorm_le_of_finite_cover hq0 hqt hf hcover' hB'
  rw [Fintype.card_coe, hcard, nat_pow_rpow hd, Measure.restrict_restrict_of_subset subset_rfl] at h
  have hmul := eLpNorm_cube_eq hd x hNr f
  rw [← hW] at hmul
  have hsq : Real.sqrt ((N : ℝ) * r) * Real.sqrt ((N : ℝ) * r) = (N : ℝ) * r :=
    Real.mul_self_sqrt hNr.le
  calc ENNReal.ofReal ((N : ℝ) * r) * avgLpNorm (2 * d : ℕ) W f
      = ENNReal.ofReal (Real.sqrt ((N : ℝ) * r)) *
          (ENNReal.ofReal (Real.sqrt ((N : ℝ) * r)) * avgLpNorm (2 * d : ℕ) W f) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsq]
    _ = ENNReal.ofReal (Real.sqrt ((N : ℝ) * r)) * eLpNorm f (2 * d : ℕ) (volume.restrict W) := by
        rw [hmul]
    _ ≤ _ := mul_le_mul' le_rfl h

end IsotropicDrift.Construction.UpdateStep7

end
