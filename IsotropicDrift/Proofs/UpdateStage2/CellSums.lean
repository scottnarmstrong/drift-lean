/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.UpdateConcentration.CellGeometry
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `Σ_W |W| |p_W|² ≤ C 𝖭²` (Section 11)

For cells `x_W = x₀ + H k`, `k ∈ K`, with `3W/2 ⊆ B` and `|m_k| ≤ B₀`:
`Σ_k H^d m_k² ≤ 2^d B₀² |B|`.  With `m_k = |p_W| ≤ C_F S^{1-d}` and `|B| ≤ (12 S)^d` this is the bound
`Σ_W |W||p_W|² ≤ C 𝖭²`, `𝖭² = S^{2-d}`, of the print.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- `Σ_k (1.5 H)^d ≤ 2^d |B|` for cells with `3W/2 ⊆ B`. -/
theorem sum_cell_volume_le {H : ℝ} (hH : 0 < H) (x₀ : Vec d) (K : Finset (Fin d → ℤ))
    {B : Set (Vec d)} (hB : Bornology.IsBounded B)
    (hsub : ∀ k ∈ K, cube (x₀ + H • latticePoint k) (1.5 * H) ⊆ B) :
    ∑ _k ∈ K, (1.5 * H) ^ d ≤ 2 ^ d * (volume B).toReal := by
  have hfin : volume B < ⊤ := hB.measure_lt_top
  have hg : IntegrableOn (fun _ : Vec d => (1 : ℝ)) B := integrableOn_const hfin.ne
  have h := UpdateConcentration.sum_setIntegral_cube_le hH x₀ K hsub hg (fun _ => zero_le_one)
  have hv : ∀ k ∈ K, ∫ y in cube (x₀ + H • latticePoint k) (1.5 * H), (1 : ℝ) = (1.5 * H) ^ d := by
    intro _ _
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Foundations.PoincareForms.volume_cube _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.sum_congr rfl hv] at h
  simpa [setIntegral_const, Measure.real] using h

/-- **`Σ_W |W| m_W² ≤ 2^d B₀² |B|`**. -/
theorem sum_cell_sq_le {H : ℝ} (hH : 0 < H) (x₀ : Vec d) (K : Finset (Fin d → ℤ))
    {B : Set (Vec d)} (hB : Bornology.IsBounded B)
    (hsub : ∀ k ∈ K, cube (x₀ + H • latticePoint k) (1.5 * H) ⊆ B) (m : (Fin d → ℤ) → ℝ)
    {B₀ : ℝ} (hm : ∀ k ∈ K, |m k| ≤ B₀) :
    ∑ k ∈ K, H ^ d * m k ^ 2 ≤ 2 ^ d * B₀ ^ 2 * (volume B).toReal := by
  have hv := sum_cell_volume_le hH x₀ K hB hsub
  have hHd : H ^ d ≤ (1.5 * H) ^ d := pow_le_pow_left₀ hH.le (by linarith only [hH]) d
  calc ∑ k ∈ K, H ^ d * m k ^ 2 ≤ ∑ _k ∈ K, (1.5 * H) ^ d * B₀ ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 : m k ^ 2 ≤ B₀ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm k hk) 2
        exact mul_le_mul hHd h1 (sq_nonneg _) (by positivity)
    _ = (∑ _k ∈ K, (1.5 * H) ^ d) * B₀ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ 2 ^ d * (volume B).toReal * B₀ ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = 2 ^ d * B₀ ^ 2 * (volume B).toReal := by ring

end IsotropicDrift.UpdateStage2

end
