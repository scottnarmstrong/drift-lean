/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Events

/-!
# Definitions for `l.separated` and `l.contact` (Section 14)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

open scoped Classical in
/-- `X_k(𝒜)`: the number of `k`-element subsets of `𝒜 ⊂ ℤ^d` with points at mutual sup distance
at least `64 r_h` at each of which `F_h` occurs (Section 14). -/
noncomputable def sepFailureCount (p : ConstructionParams d) (kit : Kit d) (run : Run d) (h k : ℕ)
    (A : Finset (Fin d → ℤ)) (ω : Realization d) : ℕ :=
  ((A.powersetCard k).filter fun W =>
    (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint w')) ∧
      ∀ w ∈ W, failure p run h (good p kit run h) w ω).card

/-- `q_h = e^{-m_h²} + C 2^Υ r_h^{d - Υδ₁}` (Section 14). -/
noncomputable def failureBound (C : ℝ) (p : ConstructionParams d) (h : ℕ) : ℝ :=
  Real.exp (-((p.S.m h : ℝ) ^ 2)) +
    C * 2 ^ p.K.upsilon p.α *
      p.S.r h ^ ((d : ℝ) - p.K.upsilon p.α * p.K.delta1 p.α)

/-- The groups admitted at stage `j` whose repair balls meet the closed unit cube about `z`
(Section 14). -/
def contactGroups (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (j : ℕ) (z : Fin d → ℤ) (ω : Realization d) : Set (GroupBall d) :=
  let c := RepairCtx.ofRun p (good p kit run) run ω
  {γ ∈ c.admitted (j - 1) | (closure (cube (latticePoint z) 1) ∩ repairBall γ).Nonempty}

/-- The contact event `𝒲_j(z)` (Section 14). -/
def contactEvent (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (j : ℕ) (z : Fin d → ℤ) : Set (Realization d) :=
  {ω | (contactGroups p kit run j z ω).Nonempty}

/-- The number `N^core_j(z)` of cores of the contact group, zero off the contact event
(Section 14). The uniqueness in `contact` identifies this sum with the number for that group. -/
noncomputable def contactCores (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (j : ℕ) (z : Fin d → ℤ) (ω : Realization d) : ℕ :=
  ∑ᶠ γ ∈ contactGroups p kit run j z ω, (groupCores γ).ncard

/-- The core hit event `E_j` (Section 14), empty for `j ≤ 8`. -/
def coreHitEvent (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (j : ℕ) (z : Fin d → ℤ) : Set (Realization d) :=
  let c := RepairCtx.ofRun p (good p kit run) run
  {ω | 9 ≤ j ∧ ∃ γ ∈ (c ω).admitted (j - 1), ∃ co ∈ groupCores γ,
    (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty}


end IsotropicDrift.Construction

end
