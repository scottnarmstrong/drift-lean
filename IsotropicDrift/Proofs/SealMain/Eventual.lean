/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-!
# From an eventual choice of `η` to a threshold `η₀`

An eventual statement for `η → 0⁺` gives a threshold `η₀` with `0 < η₀ ≤ c` such that the statement
holds for every `η ∈ (0, η₀]`.  This is the passage from `∀ᶠ η in 𝓝[>] 0` (the statements) to
`η ≤ η₀` (the theorem).
-/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.SealMain

/-- A threshold `η₀ ∈ (0, c]` below which an eventual property of `η → 0⁺` holds. -/
theorem sealMain_exists_threshold {P : ℝ → Prop} (h : ∀ᶠ η in 𝓝[>] (0 : ℝ), P η) {c : ℝ}
    (hc : 0 < c) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ c ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → P η := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hu' : (0 : ℝ) < u := hu
  refine ⟨min (u / 2) c, lt_min (by linarith) hc, min_le_right _ _, fun η hη hηle => ?_⟩
  exact hsub ⟨hη, lt_of_le_of_lt hηle ((min_le_left _ _).trans_lt (by linarith))⟩

end IsotropicDrift.SealMain
