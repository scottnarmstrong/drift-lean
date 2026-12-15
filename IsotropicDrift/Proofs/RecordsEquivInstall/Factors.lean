/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Unit
public import IsotropicDrift.Proofs.RecordsEquivInstall.ActiveUnion
import IsotropicDrift.Proofs.UpdateCovariance.Geometry

/-!
# The installation factors under a motion (`p.records`(v), Section 13)

For the moved witnesses `g_γ`, the cutoff `ζ_γ` and the product `g_all` move pointwise. The
primitive `𝐏_γ` and the correction `h^add_γ` move almost everywhere, by the covariance and the
locality clauses of `p.sweep` (iv) applied to the canonical active union.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RepairCtx.InstMoved

variable {g : UpdCovMotion d} {M : Motion d} {c cz : RepairCtx d} {n : ℕ}

theorem gGroup_move (hm : InstMoved g M c cz n) (γ : GroupBall d) (w : InstallWitness d)
    (y : Vec d) :
    cz.gGroup n (M.moveGroup γ) (moveWitness g w) (g.T y) = c.gGroup n γ w y := by
  have hmem : g.T y ∈ repairBall (M.moveGroup γ) ↔ y ∈ repairBall γ := by
    rw [hm.repairBall_eq]
    exact g.mem_image_T
  unfold RepairCtx.gGroup
  by_cases hy : y ∈ repairBall γ
  · rw [ite_eq_left (hmem.2 hy), ite_eq_left hy, hm.zeta_move]
    simp only [moveWitness, UpdCovMotion.actScalar_T]
  · rw [ite_eq_right (mt hmem.1 hy), ite_eq_right hy]

/-- The family of witnesses moved along the moved groups. -/
noncomputable def wMoved (g : UpdCovMotion d) (M : Motion d) (w : GroupBall d → InstallWitness d) :
    GroupBall d → InstallWitness d := by
  classical
  exact fun γ' => if h : ∃ γ, M.moveGroup γ = γ' then moveWitness g (w h.choose) else ⟨0, 0, 0⟩

theorem wMoved_apply (w : GroupBall d → InstallWitness d) (γ : GroupBall d) :
    wMoved g M w (M.moveGroup γ) = moveWitness g (w γ) := by
  have h : ∃ γ', M.moveGroup γ' = M.moveGroup γ := ⟨γ, rfl⟩
  unfold wMoved
  rw [dite_eq_left h, M.moveGroup_injective h.choose_spec]

theorem gAll_move (hm : InstMoved g M c cz n) (w : GroupBall d → InstallWitness d) (y : Vec d) :
    cz.gAll n (wMoved g M w) (g.T y) = c.gAll n w y := by
  unfold RepairCtx.gAll
  rw [hm.admitted, finprod_mem_image M.moveGroup_injective.injOn]
  refine finprod_mem_congr rfl fun γ _ => ?_
  rw [wMoved_apply]
  exact hm.gGroup_move γ (w γ) y

end RepairCtx.InstMoved

end IsotropicDrift.Construction

end
