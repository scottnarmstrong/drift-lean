/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts

/-!
# Frame lemmas for the assembly of `update_d`

A pointwise weakening for `EventuallyDim`, a kit that carries only a prescribed mollifier (the
weight families read the kit through its mollifier alone), and the independence of
`IsCurrentWeight` from the other kit fields.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- Pointwise weakening under `EventuallyDim`. -/
theorem eventuallyDim_mono {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : EventuallyDim d Φ) (himp : ∀ K E, Φ K E → Ψ K E) : EventuallyDim d Ψ := by
  unfold EventuallyDim at h ⊢
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K a b c e f E g h' i
  exact himp K E (h K a b c e f E g h' i)

/-- A kit whose operators are zero, with the given mollifier and partition. -/
@[expose] noncomputable def zeroKit (mollifier partition : PDE.Vec d → ℝ) : Kit d where
  lift := fun _ _ _ _ _ _ => 0
  ext := fun _ _ _ => 0
  fillPhi := fun _ _ _ _ => 0
  fillL := fun _ _ _ _ => 0
  fillLAdj := fun _ _ _ _ => 0
  fillComp := fun _ _ _ _ => 0
  sweepQ := fun _ _ _ _ _ _ _ _ _ => 0
  sweepTheta := fun _ _ _ _ _ _ _ _ _ => 0
  currentRep := fun _ _ _ _ _ _ => 0
  mollifier := mollifier
  partition := partition

/-- `IsCurrentWeight` reads the kit through its mollifier only. -/
theorem isCurrentWeight_congr (p : ConstructionParams d) {kit kit' : Kit d}
    (h : kit.mollifier = kit'.mollifier) (n ν : ℕ) (z : Fin d → ℤ)
    (a : (Fin d → ℤ) → PDE.Vec d) :
    IsCurrentWeight p kit n ν z a ↔ IsCurrentWeight p kit' n ν z a := by
  unfold IsCurrentWeight
  rw [h]

/-- The maximum with `0` does not change the range `D_ν`. -/
theorem updateRange_max (p : ConstructionParams d) (C : ℝ) (n ν : ℕ) :
    UpdateConcentration.updateRange p (max C 0) n ν = UpdateConcentration.updateRange p C n ν := by
  unfold UpdateConcentration.updateRange
  split_ifs with h
  · have hc : ⌈3 * max C 0 * (p.S.capN (n + 8) : ℝ)⌉₊ = ⌈3 * C * (p.S.capN (n + 8) : ℝ)⌉₊ := by
      rcases le_total C 0 with hC | hC
      · have h1 : 3 * C * (p.S.capN (n + 8) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
        rw [max_eq_right hC, Nat.ceil_eq_zero.mpr h1]
        simp
      · rw [max_eq_left hC]
    rw [hc]
  · rfl

end IsotropicDrift.UpdateD

end
