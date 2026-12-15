/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The factor `g_all^{±1}` of an installation on the observation cube (Section 14)

Off the core hit event `E_j`, on the closed unit cube the product `g_all` of the installed factors
is `g_γ` for the contact group `γ` (all other groups miss the cube), and `g_γ = 1 + ζ_γ (u_γ - 1)`
lies between `1` and `u_γ`; by `l.unit`(i) the unit-solution `u_γ` lies in `[H₀^{-N}, H₀^N]` off
the balls `B̄_{3.5 r_core}(y)`, which the cube misses off `E_j`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem zeta_mem_unit (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hγ : 0 < γ.radius)
    (x : PDE.Vec d) : 0 ≤ c.zeta n γ x ∧ c.zeta n γ x ≤ 1 := by
  unfold RepairCtx.zeta
  exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity)), min_le_left _ _⟩

private theorem gGroup_between (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hγ : 0 < γ.radius)
    (w : InstallWitness d) {x : PDE.Vec d} {H : ℝ} (hH : 1 ≤ H) (hx : x ∈ repairBall γ)
    (hu : H⁻¹ ≤ w.u x ∧ w.u x ≤ H) :
    H⁻¹ ≤ c.gGroup n γ w x ∧ c.gGroup n γ w x ≤ H := by
  have hz := zeta_mem_unit c n hγ x
  have hH' : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
  unfold RepairCtx.gGroup
  simp only [hx, ↓reduceIte]
  obtain ⟨hz0, hz1⟩ := hz
  constructor
  · nlinarith only [hz0, hz1, hu.1, hH']
  · nlinarith only [hz0, hz1, hu.2, hH]

private theorem finprod_mem_eq_single' {α β : Type*} [CommMonoid β] {s : Set α} {f : α → β}
    {a : α} (ha : a ∈ s) (h : ∀ x ∈ s, x ≠ a → f x = 1) : ∏ᶠ x ∈ s, f x = f a := by
  rw [finprod_mem_def]
  rw [finprod_eq_single _ a]
  · exact mulIndicator_of_mem ha f
  · intro x hxa
    by_cases hx : x ∈ s
    · rw [mulIndicator_of_mem hx]; exact h x hx hxa
    · rw [mulIndicator_of_notMem hx]

/-- (Section 14) Off `E_j` the factor `g_all^{±1}` on the closed unit cube is at most `H₀^{N_core}`,
where `N_core = N^core_j(z)` is zero off the contact event. `hunit` is the clause (i) of
`l.unit` (Section 13, statement `unit_trace_solution`); `hcorepos` says that cores have positive
radius. -/
theorem unit_factor_bound {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    (hd : 0 < d) {j : ℕ} (hj : 9 ≤ j) (hsize : Real.sqrt d ≤ p.S.r (j - 1))
    (z : Fin d → ℤ) {ω : Realization d}
    (hunit : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted (j - 1),
      ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
        (RepairCtx.ofRun p (good p kit run) run ω).IsUnitSolution (j - 1) γ u du →
          ContinuousOn u (repairBall γ) →
          ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard)
    (hcorepos : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted (j - 1),
      ∀ co ∈ groupCores γ, 0 < co.radius)
    (hH0 : 1 ≤ 2 * p.K.cShell)
    (w : GroupBall d → InstallWitness d)
    (hw : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted (j - 1),
      (RepairCtx.ofRun p (good p kit run) run ω).IsWitness (j - 1) γ (w γ))
    (hω : ω ∉ coreHitEvent p kit run j z) :
    ∀ x ∈ closure (cube (latticePoint z) 1),
      0 < (RepairCtx.ofRun p (good p kit run) run ω).gAll (j - 1) w x ∧
      (RepairCtx.ofRun p (good p kit run) run ω).gAll (j - 1) w x ≤
          (2 * p.K.cShell) ^ contactCores p kit run j z ω ∧
        ((RepairCtx.ofRun p (good p kit run) run ω).gAll (j - 1) w x)⁻¹ ≤
          (2 * p.K.cShell) ^ contactCores p kit run j z ω := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  intro x hx
  by_cases hcon : ω ∈ contactEvent p kit run j z
  · obtain ⟨γ0, hγ0, huniq⟩ := contactGroup_unique (kit := kit) (run := run) hd hsize z hcon
    have hγ0adm : γ0 ∈ c.admitted (j - 1) := hγ0.1
    have hpos0 : 0 < γ0.radius := c.install_radius_pos (j - 1) hd hγ0adm
    have hcores : contactCores p kit run j z ω = (groupCores γ0).ncard := by
      have : contactGroups p kit run j z ω = {γ0} := by
        ext γ
        exact ⟨fun h => huniq γ h, fun h => by rw [mem_singleton_iff.mp h]; exact hγ0⟩
      unfold contactCores
      rw [this, finsum_mem_singleton]
    have hg : c.gAll (j - 1) w x = c.gGroup (j - 1) γ0 (w γ0) x := by
      unfold RepairCtx.gAll
      refine finprod_mem_eq_single' hγ0adm fun γ hγ hne => ?_
      unfold RepairCtx.gGroup
      have hxn : x ∉ repairBall γ := fun hxγ => hne (huniq γ ⟨hγ, x, hx, hxγ⟩)
      simp only [hxn, ↓reduceIte]
    rw [hcores, hg]
    by_cases hxr : x ∈ repairBall γ0
    · have hnot : x ∈ repairBall γ0 \ ⋃ co ∈ groupCores γ0, closedEBall co.center (3.5 * co.radius) := by
        refine ⟨hxr, ?_⟩
        intro hmem
        obtain ⟨co, hco, hxco⟩ := mem_iUnion₂.mp hmem
        apply hω
        refine ⟨hj, γ0, hγ0adm, co, hco, x, hx, ?_⟩
        have hr := hcorepos γ0 hγ0adm co hco
        change PDE.vecEuclideanNorm (x - co.center) < 3.65 * co.radius
        have : PDE.vecEuclideanNorm (x - co.center) ≤ 3.5 * co.radius := hxco
        linarith only [this, hr]
      have hW := hw γ0 hγ0adm
      have hu := hunit γ0 hγ0adm (w γ0).u (w γ0).du hW.1 hW.2.1 x hnot
      have hHN : 1 ≤ (2 * p.K.cShell) ^ (groupCores γ0).ncard := one_le_pow₀ hH0
      obtain ⟨h1, h2⟩ := gGroup_between c (j - 1) hpos0 (w γ0) hHN hxr hu
      have hgpos : 0 < c.gGroup (j - 1) γ0 (w γ0) x :=
        lt_of_lt_of_le (inv_pos.mpr (by linarith only [hHN])) h1
      refine ⟨hgpos, h2, ?_⟩
      calc (c.gGroup (j - 1) γ0 (w γ0) x)⁻¹
          ≤ ((2 * p.K.cShell) ^ (groupCores γ0).ncard)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr (by linarith only [hHN])) h1
        _ = _ := inv_inv _
    · have h1 : c.gGroup (j - 1) γ0 (w γ0) x = 1 := by
        unfold RepairCtx.gGroup; simp only [hxr, ↓reduceIte]
      have hHN : 1 ≤ (2 * p.K.cShell) ^ (groupCores γ0).ncard := one_le_pow₀ hH0
      rw [h1, inv_one]
      exact ⟨one_pos, hHN, hHN⟩
  · have hg : c.gAll (j - 1) w x = 1 := by
      unfold RepairCtx.gAll
      refine finprod_mem_eq_one_of_forall_eq_one fun γ hγ => ?_
      unfold RepairCtx.gGroup
      have hxn : x ∉ repairBall γ := fun hxγ => hcon ⟨γ, hγ, x, hx, hxγ⟩
      simp only [hxn, ↓reduceIte]
    have hcores : contactCores p kit run j z ω = 0 := by
      have : contactGroups p kit run j z ω = ∅ := by
        ext γ
        simp only [mem_empty_iff_false, iff_false]
        intro h
        exact hcon ⟨γ, h⟩
      unfold contactCores
      rw [this]
      simp
    rw [hg, hcores, pow_zero, inv_one]
    exact ⟨one_pos, le_rfl, le_rfl⟩

end IsotropicDrift.Construction

end
