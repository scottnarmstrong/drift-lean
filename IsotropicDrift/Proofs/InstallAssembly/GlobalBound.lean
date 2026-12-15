/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# Proposition `p.install`(ii), second bound, from the bound for one group

Since the repair balls are disjoint, `g_all - 1` and `h^add_all` at a point are those of one
group (Section 13, (f) and the end of `(ii)`): a uniform bound `K` for each group off a set
`U` is a bound for the totals a.e. off `U`.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem instAsm_matOpNorm_zero : matOpNorm (0 : PDE.Mat d) = 0 :=
  le_antisymm (matOpNorm_le_of_opNormLe le_rfl fun ξ => by
    have e : PDE.matVecMul (0 : PDE.Mat d) ξ = 0 := by
      funext i
      simp [PDE.matVecMul_apply]
    rw [e, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]) (matOpNorm_nonneg' _)

/-- **`p.install`(ii), second bound, adapter.** -/
theorem instAsm_global_bound (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (U : Set (PDE.Vec d)) (K : ℝ) (hK : 0 ≤ K)
    (hgroup : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ U →
      |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤ K) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ U →
      |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤ K := by
  have hcount := instAsm_admitted_countable c n hR
  have hall := (ae_ball_iff hcount).mpr hgroup
  filter_upwards [hall] with x hx hxU
  by_cases hex : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  · obtain ⟨γ, hγ, hxγ⟩ := hex
    rw [instAsm_gAll_eq c n w hγ hxγ, instAsm_hAddAll_eq c kit n w (fun γ hγ => (hR γ hγ).le) hγ hxγ]
    exact hx γ hγ hxU
  · push Not at hex
    have h1 : c.gAll n w x = 1 := by
      unfold RepairCtx.gAll
      exact finprod_mem_eq_one_of_forall_eq_one fun γ hγ =>
        instAsm_gGroup_eq_one_of_notMem c n γ (w γ) (hex γ hγ)
    have h2 : c.hAddAll kit n w x = 0 := by
      unfold RepairCtx.hAddAll
      exact finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ =>
        instAsm_haddGroup_eq_zero_of_notMem c kit n γ (w γ) (hex γ hγ) (hR γ hγ).le
    rw [h1, h2, sub_self, abs_zero, instAsm_matOpNorm_zero, add_zero]
    exact hK

end IsotropicDrift.Construction

end
