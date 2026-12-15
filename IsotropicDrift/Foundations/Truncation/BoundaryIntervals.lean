/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PDEFoundation.Ambient.EuclideanNorm

/-!
# Boundary value intervals

These are the intervals used in part (ii) of Lemma l.truncation. An empty
hole contributes the empty interval, as specified in
Section 8.
-/

public section

open Set
open PDE

namespace IsotropicDrift.Foundations.Truncation

/-- The closed interval between the extreme logarithmic values on the boundary
of a domain or hole. A set with empty boundary contributes the empty set. -/
@[expose] noncomputable def boundaryLogInterval {d : ℕ}
    (h : Vec d → ℝ) (H : Set (Vec d)) : Set ℝ := by
  classical
  exact if (frontier H).Nonempty then
    Icc (sInf ((Real.log ∘ h) '' frontier H)) (sSup ((Real.log ∘ h) '' frontier H))
  else ∅

/-- On a nonempty compact boundary, the interval endpoints are attained. -/
theorem exists_boundaryLogInterval_endpoints {d : ℕ} {h : Vec d → ℝ} {H : Set (Vec d)}
    (hcompact : IsCompact (frontier H)) (hne : (frontier H).Nonempty)
    (hh : ContinuousOn (Real.log ∘ h) (frontier H)) :
    ∃ x ∈ frontier H, ∃ y ∈ frontier H,
      IsLeast ((Real.log ∘ h) '' frontier H) (Real.log (h x)) ∧
      IsGreatest ((Real.log ∘ h) '' frontier H) (Real.log (h y)) ∧
      boundaryLogInterval h H = Icc (Real.log (h x)) (Real.log (h y)) := by
  have hc := hcompact.image_of_continuousOn hh
  obtain ⟨a, ha⟩ := hc.exists_isLeast (hne.image _)
  obtain ⟨b, hb⟩ := hc.exists_isGreatest (hne.image _)
  obtain ⟨x, hx, rfl⟩ := ha.1
  obtain ⟨y, hy, rfl⟩ := hb.1
  refine ⟨x, hx, y, hy, ha, hb, ?_⟩
  rw [boundaryLogInterval, ite_eq_left hne, ha.csInf_eq, hb.csSup_eq]
  rfl

/-- The boundary of the empty hole contributes no logarithmic values. -/
@[simp] theorem boundaryLogInterval_empty {d : ℕ} (h : Vec d → ℝ) :
    boundaryLogInterval h ∅ = ∅ := by
  simp [boundaryLogInterval]

end IsotropicDrift.Foundations.Truncation
