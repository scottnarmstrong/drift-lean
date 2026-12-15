/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Clusters
public import IsotropicDrift.Proofs.RecordsEquivariant.Merge
public import IsotropicDrift.Construction.Admission

/-!
# Cores, candidates and groups under a motion (`p.records`(v), steps 2–4; Section 13)

The balls of cores, candidates and groups are moved by the motion, with the ancestries moved along.
The inputs of the three merges of `d.admission` and their outputs are the moved ones.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace Motion

variable (M : Motion d)

/-- The ancestry elements of a core ball (records and labels) moved by `M`. -/
noncomputable def moveAnc : Record d ⊕ Label d → Record d ⊕ Label d :=
  Sum.map M.moveRecord (mapLabel M.e)

/-- The ball of a core, moved. -/
noncomputable def moveCore : CoreBall d → CoreBall d := M.moveBall M.moveAnc

/-- The candidate, moved. -/
noncomputable def moveCand : CandBall d → CandBall d := M.moveBall M.moveCore

/-- The group, moved. -/
noncomputable def moveGroup : GroupBall d → GroupBall d := M.moveBall M.moveCand

theorem mapLabel_injective : Function.Injective (mapLabel M.e) := by
  rintro ⟨c, r, g⟩ ⟨c', r', g'⟩ h
  simp only [mapLabel, Label.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [M.e.injective h1]

theorem moveAnc_injective : Function.Injective M.moveAnc :=
  Sum.map_injective.2 ⟨M.moveRecord_injective, M.mapLabel_injective⟩

theorem moveCore_injective : Function.Injective M.moveCore :=
  moveBall_injective M.moveAnc_injective

theorem moveCand_injective : Function.Injective M.moveCand :=
  moveBall_injective M.moveCore_injective

theorem moveGroup_injective : Function.Injective M.moveGroup :=
  moveBall_injective M.moveCand_injective

theorem moveAnc_inl (q : Record d) : M.moveAnc (Sum.inl q) = Sum.inl (M.moveRecord q) := rfl

theorem moveAnc_inr (β : Label d) : M.moveAnc (Sum.inr β) = Sum.inr (mapLabel M.e β) := rfl

theorem exists_inl_mem_moveAnc_image (S : Set (Record d ⊕ Label d)) :
    (∃ q : Record d, Sum.inl q ∈ M.moveAnc '' S) ↔ ∃ q : Record d, Sum.inl q ∈ S := by
  constructor
  · rintro ⟨q, x, hx, hxq⟩
    obtain ⟨q0, rfl⟩ := M.moveRecord_surjective q
    cases x with
    | inl a =>
      have : a = q0 := M.moveRecord_injective (Sum.inl_injective hxq)
      exact ⟨a, hx⟩
    | inr b => simp [moveAnc] at hxq
  · rintro ⟨q, hq⟩
    exact ⟨M.moveRecord q, Sum.inl q, hq, rfl⟩

end Motion

end IsotropicDrift.Construction

end
