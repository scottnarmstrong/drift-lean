/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission

/-!
# `p.records`, step 6: the cutoff `θ_γ` (Section 13)

`θ_γ = 1 - ∏_{α ∈ γ}(1 - φ_α)` with `0 ≤ φ_α ≤ 1` takes values in `[0, 1]`, and `θ_γ(x) ≠ 0` only
if `φ_α(x) ≠ 0` for some candidate `α` of `γ`.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

theorem recordsSeal_phi_mem (c : RepairCtx d) (n : ℕ) (α : CandBall d) (x : PDE.Vec d)
    (hα : 0 < cRad d * α.radius) : 0 ≤ c.phi n α x ∧ c.phi n α x ≤ 1 := by
  unfold RepairCtx.phi
  refine ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity)), min_le_left _ _⟩

theorem recordsSeal_theta_ne_zero (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (x : PDE.Vec d)
    (h : c.theta n γ x ≠ 0) : ∃ α ∈ γ.ancestry, c.phi n α x ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  unfold RepairCtx.theta
  rw [finprod_mem_congr rfl (fun α hα => by rw [hno α hα, sub_zero])]
  simp

/-- `0 ≤ θ_γ ≤ 1`, for a finite ancestry of positive radii. -/
theorem recordsSeal_theta_mem (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (x : PDE.Vec d)
    (hfin : γ.ancestry.Finite) (hα : ∀ α ∈ γ.ancestry, 0 < cRad d * α.radius) :
    0 ≤ c.theta n γ x ∧ c.theta n γ x ≤ 1 := by
  unfold RepairCtx.theta
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  have h0 : ∀ α ∈ hfin.toFinset, 0 ≤ 1 - c.phi n α x := fun α hα' =>
    sub_nonneg.mpr (recordsSeal_phi_mem c n α x (hα α (hfin.mem_toFinset.mp hα'))).2
  have h1 : ∀ α ∈ hfin.toFinset, 1 - c.phi n α x ≤ 1 := fun α hα' =>
    sub_le_self _ (recordsSeal_phi_mem c n α x (hα α (hfin.mem_toFinset.mp hα'))).1
  constructor
  · linarith only [Finset.prod_le_one₀ h0 h1]
  · linarith only [Finset.prod_nonneg h0]

end IsotropicDrift.Construction.RecordsSeal

end
