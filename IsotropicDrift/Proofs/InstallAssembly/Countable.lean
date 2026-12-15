/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.Cube
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A hierarchy with a finite count per cube is countable

If every cube of side `T_k` contains finitely many labels of generation `k`, the set of labels
is countable: each generation is covered by the countably many cubes `(T_k/2) z + T_k □₀`,
`z ∈ ℤ^d` (used to exchange "a.e." and "for all labels" in Section 13, (f)).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **A label set with finitely many labels per cube and generation is countable.** -/
theorem instAsm_labels_countable (H : Set (Label d)) (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (hfin : ∀ k : ℕ, ∀ y : PDE.Vec d,
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (T k)}.Finite) : H.Countable := by
  have hsub : H ⊆ ⋃ k : ℕ, ⋃ z : Fin d → ℤ, {β ∈ H | β.generation = k ∧
      β.center ∈ cube (fun i => (T k / 2) * (z i : ℝ)) (T k)} := by
    intro β hβ
    refine mem_iUnion.mpr ⟨β.generation, mem_iUnion.mpr ⟨fun i =>
      ⌊β.center i / (T β.generation / 2) + 1 / 2⌋, hβ, rfl, ?_⟩⟩
    intro i _
    have hT2 : 0 < T β.generation / 2 := by have := hT β.generation; positivity
    set t : ℝ := β.center i / (T β.generation / 2) with ht
    have hm1 : ((⌊t + 1 / 2⌋ : ℤ) : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hm2 : t + 1 / 2 < ((⌊t + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hne : T β.generation ≠ 0 := (hT _).ne'
    have e : β.center i = (T β.generation / 2) * t := by
      rw [ht]
      field_simp
    have hlt : (T β.generation / 2) * (t - ⌊t + 1 / 2⌋) < T β.generation / 2 * (1 / 2) := by
      exact mul_lt_mul_of_pos_left (by linarith only [hm2]) hT2
    have hgt : T β.generation / 2 * (-(1 / 2)) ≤ (T β.generation / 2) * (t - ⌊t + 1 / 2⌋) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm1]) hT2.le
    show T β.generation / 2 * ((⌊t + 1 / 2⌋ : ℤ) : ℝ) - T β.generation / 2 < β.center i ∧
      β.center i < T β.generation / 2 * ((⌊t + 1 / 2⌋ : ℤ) : ℝ) + T β.generation / 2
    constructor
    · rw [e]
      nlinarith only [hlt, hgt, hT2]
    · rw [e]
      nlinarith only [hlt, hgt, hT2]
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k => Set.countable_iUnion fun z => ?_)
  exact (hfin k _).countable

end IsotropicDrift.Construction

end
