/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.InstallAssembly.MatNorm
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.UnitB.HarnackClosure

/-!
# Proposition `p.install`(ii), first bound: from the primitive to `g_γ`, `h^add_γ`

Adapter from `e.rep.profile` (a bound for `|u_γ - 1| + |𝐏_γ|` on `B_{1.49 R_rep}(x_γ)` off the
removed set, with the Frobenius norm `matNorm` of the primitive) to the first bound of
`p.install`(ii) (Section 13): `|g_γ - 1| + |h^add_γ|` with the operator norm.
Here `g_γ = 1 + ζ_γ (u_γ - 1)` in `W_γ`, `h^add_γ = ζ_γ 𝐏_γ` in `B_{1.50 R_rep}(x_γ)`,
`0 ≤ ζ_γ ≤ 1`, and both vanish off the support `B̄_{1.49 R_rep}(x_γ)` of `ζ_γ`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The cutoff takes values in `[0, 1]`. -/
theorem instAsm_zeta_mem_Icc (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hγ : 0 < γ.radius)
    (x : Vec d) : 0 ≤ c.zeta n γ x ∧ c.zeta n γ x ≤ 1 := by
  unfold RepairCtx.zeta
  have h : 0 < 0.21 * γ.radius := by positivity
  exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) h.le), min_le_left _ _⟩

/-- At a point of `B_{1.49 R}(x_γ)` the bound `B x` for `|u_γ - 1| + |𝐏_γ|` (Frobenius norm)
bounds `|g_γ - 1| + |h^add_γ|` (operator norm). -/
theorem instAsm_group_bound_pointwise (c : RepairCtx d) (kit : Kit d) (n : ℕ) {γ : GroupBall d}
    (w : InstallWitness d) (hγ : 0 < γ.radius) {x : Vec d}
    (hx : x ∈ eBall γ.center (1.49 * γ.radius)) :
    |c.gGroup n γ w x - 1| + matOpNorm (c.haddGroup kit n γ w x) ≤
      |w.u x - 1| + matNorm (c.pGroup kit n γ w x) := by
  obtain ⟨hz0, hz1⟩ := instAsm_zeta_mem_Icc c n hγ x
  have hxr : x ∈ repairBall γ := by
    refine lt_of_lt_of_le (show vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius from hx) ?_
    linarith only [hγ]
  have hxb : x ∈ eBall γ.center (1.50 * γ.radius) := by
    refine lt_of_lt_of_le (show vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius from hx) ?_
    linarith only [hγ]
  have hg : |c.gGroup n γ w x - 1| ≤ |w.u x - 1| := by
    classical
    simp only [RepairCtx.gGroup, hxr, ↓reduceIte, add_sub_cancel_left, abs_mul, abs_of_nonneg hz0]
    exact mul_le_of_le_one_left (abs_nonneg _) hz1
  have hh : matOpNorm (c.haddGroup kit n γ w x) ≤ matNorm (c.pGroup kit n γ w x) := by
    classical
    simp only [RepairCtx.haddGroup, hxb, ↓reduceIte]
    exact instAsm_matOpNorm_smul_le _ hz0 hz1 _
  exact add_le_add hg hh

/-- **`p.install`(ii), first bound, adapter.** If `|u_γ - 1| + |𝐏_γ| ≤ B x` on
`B_{1.49 R}(x_γ)` off `U`, `B ≥ 0`, and `g_γ = 1`, `h^add_γ = 0` off `B̄_{1.49 R}(x_γ)`, then
`|g_γ - 1| + |h^add_γ| ≤ B x` a.e. off `U`. -/
theorem instAsm_group_bound (c : RepairCtx d) (kit : Kit d) (n : ℕ) {γ : GroupBall d}
    (w : InstallWitness d) (hγ : 0 < γ.radius) (U : Set (Vec d)) (B : Vec d → ℝ)
    (hB0 : ∀ x, 0 ≤ B x)
    (hprof : ∀ x ∈ eBall γ.center (1.49 * γ.radius), x ∉ U →
      |w.u x - 1| + matNorm (c.pGroup kit n γ w x) ≤ B x)
    (hoff : ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ w x = 1 ∧ c.haddGroup kit n γ w x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ U →
      |c.gGroup n γ w x - 1| + matOpNorm (c.haddGroup kit n γ w x) ≤ B x := by
  have hnull := harnack_volume_vecNorm_sphere γ.center (r := 1.49 * γ.radius) (by positivity)
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (x - γ.center) ≠ 1.49 * γ.radius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae] with x hxs hxU
  by_cases hxin : x ∈ eBall γ.center (1.49 * γ.radius)
  · exact (instAsm_group_bound_pointwise c kit n w hγ hxin).trans (hprof x hxin hxU)
  · have hnot : x ∉ closedEBall γ.center (1.49 * γ.radius) := by
      intro hcl
      have h1 : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius := hcl
      have h2 : ¬ vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius := hxin
      exact hxs (le_antisymm h1 (not_lt.mp h2))
    obtain ⟨h1, h2⟩ := hoff x hnot
    have hm0 : matOpNorm (0 : Mat d) = 0 :=
      le_antisymm (matOpNorm_le_of_opNormLe le_rfl fun ξ => by
        have e : matVecMul (0 : Mat d) ξ = 0 := by
          funext i
          simp [matVecMul_apply]
        rw [e, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]) (matOpNorm_nonneg' _)
    rw [h1, h2, sub_self, abs_zero, hm0, add_zero]
    exact hB0 x

end IsotropicDrift.Construction

end
