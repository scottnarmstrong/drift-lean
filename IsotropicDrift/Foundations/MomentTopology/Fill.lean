/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
import IsotropicDrift.Foundations.MomentTopology.Exterior
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The fill of a compact connected set in `ℝ^d` (Section 14)

"The *fill* `Σ̂` of a component `Σ` of `Σ₀` is the complement of the unbounded component of
`ℝ^d ∖ Σ`; it is compact and connected, and `∂Σ̂ ⊆ Σ`."

`fillOuter S` is the union of the unbounded components of `Sᶜ`, `fill S = (fillOuter S)ᶜ`.  For
`S` bounded and `d ≥ 2` the exterior of a large ball is connected (`Exterior`), so `fillOuter S`
is the single unbounded component (`fillOuter_eq_component`).

Proved here, for `S` closed and bounded (`S` connected where stated), `d ≥ 2`:
`isClosed_fill`, `isCompact_fill`, `subset_fill`, `isPreconnected_fill`, `frontier_fill_subset`,
`isPreconnected_fillOuter`.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The union of the unbounded components of the complement of `S`. -/
@[expose] def fillOuter (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | x ∈ Sᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- The **fill** of `S`: the complement of the union of the unbounded components of `Sᶜ`. -/
@[expose] def fill (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := (fillOuter S)ᶜ

theorem mem_fill_iff {S : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ fill S ↔ x ∈ S ∨ Bornology.IsBounded (connectedComponentIn Sᶜ x) := by
  simp only [fill, fillOuter, mem_compl_iff, mem_ofPred_eq, not_and, not_not]
  tauto

theorem mem_fillOuter_iff {S : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ fillOuter S ↔ x ∉ S ∧ ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x) := Iff.rfl

theorem exists_norm_gt (hd : 1 ≤ d) (t : ℝ) : ∃ x : Fin d → ℝ, t < ‖x‖ := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  refine ⟨Pi.single i0 (|t| + 1), ?_⟩
  have := norm_le_pi_norm (Pi.single i0 (|t| + 1) : Fin d → ℝ) i0
  simp only [Pi.single_eq_same, Real.norm_eq_abs] at this
  rw [abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self t]

private theorem fillOuter_subset_compl (S : Set (Fin d → ℝ)) : fillOuter S ⊆ Sᶜ := fun _ h => h.1

theorem subset_fill (S : Set (Fin d → ℝ)) : S ⊆ fill S := fun _ hx hxo => hxo.1 hx

theorem isOpen_fillOuter {S : Set (Fin d → ℝ)} (hS : IsClosed S) : IsOpen (fillOuter S) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hO : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
  refine Filter.mem_of_superset (hO.mem_nhds (mem_connectedComponentIn hx.1)) ?_
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  rw [← connectedComponentIn_eq hy]
  exact hx.2

theorem isClosed_fill {S : Set (Fin d → ℝ)} (hS : IsClosed S) : IsClosed (fill S) :=
  (isOpen_fillOuter hS).isClosed_compl

/-- A bound `‖x‖ ≤ ρ` on `S`, with `ρ ≥ 0`. -/
private theorem exists_nonneg_bound {S : Set (Fin d → ℝ)} (hS : Bornology.IsBounded S) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x ∈ S, ‖x‖ ≤ ρ := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hS
  exact ⟨max C 0, le_max_right _ _, fun x hx => le_trans (hC x hx) (le_max_left _ _)⟩

/-- For a set `S` inside the ball of radius `ρ`, `fillOuter S` is the component of `Sᶜ`
through any point outside the ball. -/
theorem fillOuter_eq_component (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hSρ : ∀ x ∈ S, ‖x‖ ≤ ρ) {w : Fin d → ℝ} (hw : ρ < ‖w‖) :
    fillOuter S = connectedComponentIn Sᶜ w := by
  have hW := isPreconnected_exterior_ball hd hρ
  have hWsub : {x : Fin d → ℝ | ρ < ‖x‖} ⊆ Sᶜ := fun x hx hxS => absurd (hSρ x hxS) (not_le.mpr hx)
  have hWC : {x : Fin d → ℝ | ρ < ‖x‖} ⊆ connectedComponentIn Sᶜ w :=
    hW.subset_connectedComponentIn hw hWsub
  have hunb : ∀ x, ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x) →
      ∃ y ∈ connectedComponentIn Sᶜ x, ρ < ‖y‖ := by
    intro x hx
    by_contra hcon
    push Not at hcon
    exact hx ((isBounded_iff_forall_norm_le).mpr ⟨ρ, hcon⟩)
  ext x
  constructor
  · rintro ⟨hx, hxu⟩
    obtain ⟨y, hyC, hyρ⟩ := hunb x hxu
    have h1 := connectedComponentIn_eq hyC
    have h2 := connectedComponentIn_eq (hWC hyρ)
    rw [h2, ← h1]
    exact mem_connectedComponentIn hx
  · intro hx
    refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
    rw [← connectedComponentIn_eq hx]
    intro hb
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hb
    obtain ⟨z, hz⟩ := exists_norm_gt (d := d) (by omega) (max C ρ)
    have := hC z (hWC (lt_of_le_of_lt (le_max_right _ _) hz))
    linarith [le_max_left C ρ]

theorem isPreconnected_fillOuter (hd : 2 ≤ d) {S : Set (Fin d → ℝ)}
    (hSb : Bornology.IsBounded S) : IsPreconnected (fillOuter S) := by
  obtain ⟨ρ, hρ, hSρ⟩ := exists_nonneg_bound hSb
  obtain ⟨w, hw⟩ := exists_norm_gt (d := d) (by omega) ρ
  rw [fillOuter_eq_component hd hρ hSρ hw]
  exact isPreconnected_connectedComponentIn

theorem isBounded_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hSb : Bornology.IsBounded S) :
    Bornology.IsBounded (fill S) := by
  obtain ⟨ρ, hρ, hSρ⟩ := exists_nonneg_bound hSb
  obtain ⟨w, hw⟩ := exists_norm_gt (d := d) (by omega) ρ
  refine (isBounded_iff_forall_norm_le).mpr ⟨ρ, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hx
  rw [fillOuter_eq_component hd hρ hSρ hw]
  exact (isPreconnected_exterior_ball hd hρ).subset_connectedComponentIn (F := Sᶜ) hw
    (fun y hy hyS => absurd (hSρ y hyS) (not_le.mpr hy)) hlt

/-- **(a)** The fill of a closed bounded set is compact. -/
theorem isCompact_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (hSb : Bornology.IsBounded S) : IsCompact (fill S) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_fill hS) (isBounded_fill hd hSb)

/-- A bounded component of `Sᶜ` lies in `fill S`. -/
theorem component_subset_fill {S : Set (Fin d → ℝ)} {y : Fin d → ℝ}
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ y)) :
    connectedComponentIn Sᶜ y ⊆ fill S := by
  intro z hz
  rw [mem_fill_iff]
  right
  rw [← connectedComponentIn_eq hz]
  exact hb

/-- **(a)** `∂Σ̂ ⊆ Σ`. -/
theorem frontier_fill_subset {S : Set (Fin d → ℝ)} (hS : IsClosed S) :
    frontier (fill S) ⊆ S := by
  rw [(isClosed_fill hS).frontier_eq]
  intro x ⟨hx, hxi⟩
  by_contra hxS
  apply hxi
  rcases mem_fill_iff.mp hx with h | hb
  · exact absurd h hxS
  · have hO : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
    exact interior_maximal (component_subset_fill hb) hO (mem_connectedComponentIn hxS)

private theorem closure_component_diff {S : Set (Fin d → ℝ)} (hS : IsClosed S) {y p : Fin d → ℝ}
    (hp : p ∈ closure (connectedComponentIn Sᶜ y)) (hpS : p ∉ S) :
    p ∈ connectedComponentIn Sᶜ y := by
  have hO : IsOpen (connectedComponentIn Sᶜ p) := hS.isOpen_compl.connectedComponentIn
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hp _ hO (mem_connectedComponentIn hpS)
  have h1 := connectedComponentIn_eq hz1
  have h2 := connectedComponentIn_eq hz2
  rw [h2, ← h1]
  exact mem_connectedComponentIn hpS

/-- **(a)** The fill of a connected closed bounded set is connected. -/
theorem isPreconnected_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (hSc : IsConnected S) : IsPreconnected (fill S) := by
  obtain ⟨s0, hs0⟩ := hSc.nonempty
  refine isPreconnected_of_forall s0 fun y hy => ?_
  by_cases hyS : y ∈ S
  · exact ⟨S, subset_fill S, hs0, hyS, hSc.isPreconnected⟩
  have hb : Bornology.IsBounded (connectedComponentIn Sᶜ y) := by
    rcases mem_fill_iff.mp hy with h | h
    · exact absurd h hyS
    · exact h
  set C := connectedComponentIn Sᶜ y with hC
  have hCsub : closure C ⊆ fill S := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact subset_fill S hpS
    · exact component_subset_fill hb (closure_component_diff hS hp hpS)
  have hne : (S ∩ closure C).Nonempty := by
    by_contra hcon
    have hcl : IsClosed C := by
      rw [← closure_subset_iff_isClosed]
      intro p hp
      by_cases hpS : p ∈ S
      · exact absurd ⟨p, hpS, hp⟩ hcon
      · exact closure_component_diff hS hp hpS
    have hclo : IsClopen C := ⟨hcl, hS.isOpen_compl.connectedComponentIn⟩
    have hCuniv : C = univ := hclo.eq_univ ⟨y, mem_connectedComponentIn hyS⟩
    obtain ⟨C0, hC0⟩ := (isBounded_iff_forall_norm_le).mp hb
    obtain ⟨z, hz⟩ := exists_norm_gt (d := d) (by omega) C0
    have := hC0 z (by rw [hCuniv]; exact mem_univ z)
    linarith
  exact ⟨S ∪ closure C, union_subset (subset_fill S) hCsub, Or.inl hs0,
    Or.inr (subset_closure (mem_connectedComponentIn hyS)),
    hSc.isPreconnected.union' hne isPreconnected_connectedComponentIn.closure⟩

/-- **(a)** Fill is connected and compact; frontier of the fill lies in `S`. -/
theorem isConnected_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (hSc : IsConnected S) : IsConnected (fill S) :=
  ⟨hSc.nonempty.mono (subset_fill S), isPreconnected_fill hd hS hSc⟩

end IsotropicDrift.Foundations
