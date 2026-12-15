/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Summing the gradient integral down the child tree -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

variable {d : ℕ}

private theorem depth_bound_succ (C K : ℝ≥0∞) (hK : 1 ≤ K) (k : ℕ) :
    C + (C * (k + 1 : ℕ) * K ^ k) * K ≤ C * (k + 2 : ℕ) * K ^ (k + 1) := by
  have hk : 1 ≤ K ^ (k + 1) := one_le_pow_of_one_le' hK _
  calc
    _ ≤ C * K ^ (k + 1) + (C * (k + 1 : ℕ) * K ^ k) * K :=
      add_le_add (by simpa only [mul_one] using mul_le_mul_right hk C) le_rfl
    _ = C * (k + 2 : ℕ) * K ^ (k + 1) := by
      rw [pow_succ K k]
      push_cast
      ring

/-- The child iteration in Section 8. Each node has a
local output and countably many children of strictly smaller depth.
The mass left outside the local output is covered by the children. -/
theorem gradient_integral_le_of_children {β : Type*}
    (U : β → Set (Vec d)) (depth : β → ℕ) (energy : β → ℝ≥0∞)
    (g : Vec d → ℝ≥0∞) (C K : ℝ≥0∞) (hK : 1 ≤ K)
    (hchildren : ∀ b : β, ∃ (W : Set (Vec d)) (J : Set (Vec d)) (next : J → β),
      J.Countable ∧ U b ⊆ W ∪ (⋃ j : J, U (next j)) ∧
      (∫⁻ x in W, g x) ≤ C * energy b ∧
      (∀ j : J, depth (next j) < depth b) ∧
      (∑' j : J, energy (next j)) ≤ K * energy b) :
    ∀ b : β, (∫⁻ x in U b, g x) ≤ C * (depth b + 1 : ℕ) * K ^ depth b * energy b := by
  have h (k : ℕ) (b : β) (hb : depth b ≤ k) :
      (∫⁻ x in U b, g x) ≤ C * (k + 1 : ℕ) * K ^ k * energy b := by
    induction k generalizing b with
    | zero =>
      obtain ⟨W, J, next, _, hcover, hW, hdesc, _⟩ := hchildren b
      have hJ : IsEmpty J := ⟨fun j => by have hh := hdesc j; omega⟩
      have hsub : U b ⊆ W := by
        intro x hx
        rcases hcover hx with hw | hc
        · exact hw
        · obtain ⟨j, _⟩ := mem_iUnion.mp hc
          exact (hJ.false j).elim
      simpa only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one] using
        (lintegral_mono_set hsub).trans hW
    | succ k ih =>
      obtain ⟨W, J, next, hcount, hcover, hW, hdesc, hsum⟩ := hchildren b
      have : Countable J := hcount.to_subtype
      have hle (j : J) : (∫⁻ x in U (next j), g x) ≤ C * (k + 1 : ℕ) * K ^ k * energy (next j) :=
        ih (next j) (by have hh := hdesc j; omega)
      calc
        _ ≤ (∫⁻ x in W, g x) + ∑' j : J, ∫⁻ x in U (next j), g x := by
          exact (lintegral_mono_set hcover).trans
            ((lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _))
        _ ≤ C * energy b + ∑' j : J, (C * (k + 1 : ℕ) * K ^ k) * energy (next j) :=
          add_le_add hW (ENNReal.tsum_le_tsum hle)
        _ ≤ C * energy b + (C * (k + 1 : ℕ) * K ^ k) * (K * energy b) := by
          rw [ENNReal.tsum_mul_left]
          exact add_le_add_right (mul_le_mul_right hsum _) _
        _ = (C + (C * (k + 1 : ℕ) * K ^ k) * K) * energy b := by rw [add_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (depth_bound_succ C K hK k) _
  exact fun b => h (depth b) b le_rfl

end IsotropicDrift.Foundations.GradientCore

end
