/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Non-vacuity of the parameter quantifiers (Appendix A)

`EventuallyDim` and `EventuallyScales` are not empty quantifiers: constants in the order of
`d.parameters` exist, and scales with a positive `η` exist.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Scales and a positive `η` in the order of `d.parameters` exist (Appendix A). -/
theorem EventuallyScales.exists {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    {Ψ : ScaleParameters K α → ℝ → Prop} (h : EventuallyScales Ψ) :
    ∃ (S : ScaleParameters K α) (η : ℝ), 0 < η ∧ Ψ S η := by
  obtain ⟨m, hm, h1⟩ := (Filter.Eventually.and h (eventually_ge_atTop 1)).exists
  obtain ⟨η, hη, hpos⟩ := (Filter.Eventually.and hm self_mem_nhdsWithin).exists
  exact ⟨⟨hα, m, h1⟩, η, hpos, hη _ rfl⟩


/-- Constants in the order of `d.parameters` exist (Appendix A). -/
theorem EventuallyDim.exists {Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : EventuallyDim d Ψ) : ∃ K E, Ψ K E := by
  obtain ⟨γA, h1, hγ0, hγ1⟩ := (h.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 32))).exists
  obtain ⟨cEff, h2, hc0, hc1⟩ :=
    (h1.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16))).exists
  obtain ⟨rSep, h3, hr⟩ := (h2.and (eventually_ge_atTop (24 * cRad d))).exists
  obtain ⟨cShell, h4, hs⟩ := (h3.and (eventually_ge_atTop (2 : ℝ))).exists
  obtain ⟨cB, h5, hb⟩ := (h4.and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨cCap, h6, hcap⟩ := (h5.and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨cDep, h7, hdep⟩ := (h6.and (eventually_ge_atTop (1 : ℝ))).exists
  have hpos : 0 < min (1 / 10 ^ 10 : ℝ) (cEff ^ 2 / 64) := lt_min (by norm_num) (by positivity)
  obtain ⟨c0, h8, hc00, hc01⟩ := (h7.and (Ioc_mem_nhdsGT hpos)).exists
  exact ⟨⟨γA, hγ0, hγ1, cEff, hc0, hc1, rSep, hr, cShell, hs, c0, hc00,
      hc01.trans (min_le_left _ _), hc01.trans (min_le_right _ _)⟩,
    ⟨cB, hb, cCap, hcap, cDep, hdep⟩, h8 _ rfl rfl rfl rfl rfl _ rfl rfl rfl⟩

end IsotropicDrift.Construction

end
