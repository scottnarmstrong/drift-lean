/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillFamily
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

/-! # Cells meeting the fills take at most `3m` values of each coordinate index (Section 14)

"Hence the cells of level `h` meeting `H_U` take at most `3m` values of each coordinate index."

A cell of side `r` has, in the coordinate `k`, the form `[θ + a r, θ + (a+1) r]` with `a : ℤ`
(`θ` an offset of the lattice).  If `H` has `π_k(H) ⊆ π_k(Σ₀)`, where `Σ₀` is the union of `m`
cubes of sup-radius `ρ` with `2 ρ ≤ 1.5 r` (the cubes `1.5q`), then at most `3m` values of `a`
occur.  For `H = H_U` (the union of the maximal fills) the hypothesis is `image_coord_compFill_subset`.
-/

public section

open Set Metric

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

private theorem card_int_Icc_le_three {α β : ℝ} (h : β - α + 1 ≤ 7 / 2) :
    (Finset.Icc ⌈α⌉ ⌊β⌋).card ≤ 3 := by
  rw [Int.card_Icc, Int.toNat_le]
  have h1 : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  have h2 : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
  by_contra hcon
  push Not at hcon
  have : (4 : ℝ) ≤ ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) := by exact_mod_cast hcon
  push_cast at this
  linarith

/-- **The `3m` bound.** -/
theorem ncard_cells_meeting_le {c : ι → Fin d → ℝ} {ρ r : ℝ} {s : Finset ι} (hr : 0 < r)
    (hρ : 2 * ρ ≤ 3 / 2 * r) (θ : ℝ) (k : Fin d) {H : Set (Fin d → ℝ)}
    (hH : (fun z : Fin d → ℝ => z k) '' H ⊆ (fun z : Fin d → ℝ => z k) '' cubeUnion c ρ s) :
    {a : ℤ | ∃ z ∈ H, θ + a * r ≤ z k ∧ z k ≤ θ + (a + 1) * r}.ncard ≤ 3 * s.card := by
  classical
  let α : ι → ℝ := fun i => (c i k - ρ - θ) / r - 1
  let β : ι → ℝ := fun i => (c i k + ρ - θ) / r
  have hsub : {a : ℤ | ∃ z ∈ H, θ + a * r ≤ z k ∧ z k ≤ θ + (a + 1) * r} ⊆
      ↑(s.biUnion fun i => Finset.Icc ⌈α i⌉ ⌊β i⌋) := by
    rintro a ⟨z, hz, h1, h2⟩
    obtain ⟨w, hw, hwz⟩ := hH ⟨z, hz, rfl⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
    have hd1 : |w k - c i k| ≤ ρ := by
      have := dist_le_pi_dist w (c i) k
      rw [Real.dist_eq] at this
      exact this.trans (mem_closedBall.mp hwi)
    rw [abs_le] at hd1
    have hwz' : w k = z k := hwz
    simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨i, hi, ?_, ?_⟩
    · rw [Int.ceil_le]
      show (c i k - ρ - θ) / r - 1 ≤ a
      rw [sub_le_iff_le_add, div_le_iff₀ hr]
      nlinarith
    · rw [Int.le_floor]
      show (a : ℝ) ≤ (c i k + ρ - θ) / r
      rw [le_div_iff₀ hr]
      nlinarith
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i ∈ s, (Finset.Icc ⌈α i⌉ ⌊β i⌋).card ≤ ∑ _i ∈ s, 3 :=
        Finset.sum_le_sum fun i _ => card_int_Icc_le_three (by
          have : β i - α i + 1 = 2 * ρ / r + 2 := by
            simp only [α, β]; field_simp; ring
          rw [this, div_add' _ _ _ hr.ne', div_le_iff₀ hr]
          nlinarith)
    _ = 3 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end IsotropicDrift.Foundations
