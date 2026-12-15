/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install

/-!
# Localization of the installation factors (Section 13)
-/

public section

open Set Function

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem haddGroup_eq_zero_off_repairBall (c : RepairCtx d) (kit : Kit d)
    (n : ℕ) (γ : GroupBall d) (w : InstallWitness d) {x : PDE.Vec d}
    (hx : x ∉ repairBall γ) : c.haddGroup kit n γ w x = 0 := by
  have hsub : eBall γ.center (1.50 * γ.radius) ⊆ repairBall γ := by
    intro y hy
    change PDE.vecEuclideanNorm (y - γ.center) < 1.50 * γ.radius at hy
    change PDE.vecEuclideanNorm (y - γ.center) < 2 * γ.radius
    have hn := Real.sqrt_nonneg (PDE.vecNormSq (y - γ.center))
    change 0 ≤ PDE.vecEuclideanNorm (y - γ.center) at hn
    linarith only [hy, hn]
  simp only [RepairCtx.haddGroup, ite_eq_right (fun h => hx (hsub h))]

/-- Within one admitted repair ball the assembled factors are the factors of that group.
The only geometric input is disjointness of the repair balls (Section 13). -/
theorem RepairCtx.installFactors_on_repairBall (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d)
    (hdisj : (c.admitted n).PairwiseDisjoint repairBall)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d} (hx : x ∈ repairBall γ) :
    c.gAll n w x = c.gGroup n γ (w γ) x ∧
      c.hAddAll kit n w x = c.haddGroup kit n γ (w γ) x := by
  classical
  have hoff (γ' : GroupBall d) (hγ' : γ' ∈ c.admitted n) (hne : γ' ≠ γ) :
      x ∉ repairBall γ' :=
    fun hx' => Set.disjoint_left.mp (hdisj hγ' hγ hne) hx' hx
  have hsingle : (↑({γ} : Finset (GroupBall d)) : Set (GroupBall d)) ⊆ c.admitted n := by
    simpa only [Finset.coe_singleton, singleton_subset_iff] using hγ
  constructor
  · unfold RepairCtx.gAll
    rw [finprod_mem_eq_prod_of_subset _ (t := {γ}) ?_ hsingle, Finset.prod_singleton]
    intro γ' h
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact h.2 (by simp only [RepairCtx.gGroup, ite_eq_right (hoff γ' h.1 hne)])
  · unfold RepairCtx.hAddAll
    rw [finsum_mem_eq_sum_of_subset _ (t := {γ}) ?_ hsingle, Finset.sum_singleton]
    intro γ' h
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact h.2 (haddGroup_eq_zero_off_repairBall c kit n γ' (w γ') (hoff γ' h.1 hne))

/-- Outside the repair balls the assembled factors are trivial (Section 13). -/
theorem RepairCtx.installFactors_off_repairBalls (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) {x : PDE.Vec d}
    (hx : ∀ γ ∈ c.admitted n, x ∉ repairBall γ) :
    c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0 := by
  constructor
  · exact finprod_mem_eq_one_of_forall_eq_one (fun γ hγ => by
      simp only [RepairCtx.gGroup, ite_eq_right (hx γ hγ)])
  · exact finsum_mem_eq_zero_of_forall_eq_zero (fun γ hγ =>
      haddGroup_eq_zero_off_repairBall c kit n γ (w γ) (hx γ hγ))

end IsotropicDrift.Construction

end
