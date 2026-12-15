/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.FillMove
public import IsotropicDrift.Proofs.UpdateDSymm.DirichletAffine
public import IsotropicDrift.Proofs.UpdateCells.CellSolution
public import IsotropicDrift.Proofs.UpdateCovariance.Data
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateCovariance.Sobolev
import IsotropicDrift.Proofs.UpdateCovariance.Trials
import IsotropicDrift.Proofs.UpdateCovarianceClose.Basics
import IsotropicDrift.Proofs.UpdateLocality.DirichletCongr
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell solutions move with the realization (Section 11)

`cell_move_det`: if the stage state `st'` and the realization `ω'` are the state `st` and the
realization `ω` moved by a motion `g : y ↦ O y + z` (`Moved`), and `u` is the cell solution of the
direction `j` on `2W` for `(st, ω)` (the Dirichlet problem of the coefficient `a_n` with the free
fill of `y ↦ y_j` as datum), then `±u(g⁻¹ ·) + z_{σ j}` is the cell solution of the direction `σ j`
on `g(2W)` for `(st', ω')`, with the gradient `±O ∇u(g⁻¹ ·)`. The datum moves by `freeFill_move`,
the Dirichlet problem by `isDirichletSolution_move` and `isDirichletSolution_affine`, the datum is
replaced a.e. by `isDirichletSolution_congr`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCovariance

variable {d : ℕ}

/-- **The cell solutions move with the realization** (Section 11), as a statement about the
parameters and the kit. -/
theorem cell_move_det (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (g : UpdCovMotion d) (st st' : State d)
      (ω ω' : Realization d), IsAdmissibleHierarchy p.S n st.labels →
      IsAdmissibleHierarchy p.S n st'.labels → g.Moved st st' ω ω' →
      ∀ (xW : Vec d) (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
        IsCellSolution p kit n st ω xW j u Du →
        ∃ (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
          IsCellSolution p kit n st' ω' (g.T xW) (g.perm j) u' Du' ∧
          ∀ᵐ y ∂(volume : Measure (Vec d)), Du' (g.T y) = g.sgn j • matVecMul g.O (Du y) := by
  refine IsotropicDrift.UpdateCells.forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl) ?_
  intro κ p kit hstand hfill _ _ _ hadm hg0 hg100 _ _ n g st st' ω ω' hH hH' hM xW j u Du hcell
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hL : 0 < 2 * p.rShifted (n + 1) :=
    mul_pos two_pos (IsotropicDrift.UpdateCells.cellSide_pos p n)
  have hsize := IsotropicDrift.UpdateCells.eight_uStar_le (p := p) (n := n) (xW := xW)
    (hadm n _ hH).2
  have hsize' := IsotropicDrift.UpdateCells.eight_uStar_le (p := p) (n := n) (xW := g.T xW)
    (hadm n _ hH').2
  have hgap := (hadm n _ hH).1
  have hgap' := (hadm n _ hH').1
  rw [hM.labels] at hH' hgap' hsize'
  obtain ⟨DG, hdir⟩ := hcell
  set L := 2 * p.rShifted (n + 1) with hLdef
  have hfree := freeFill_move hstand hfill g hH hH' hg0 hg100 hgap hgap' hL hsize hsize' j
  have hBfin : volume (cube xW L) ≠ ⊤ :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW L).isBoundedDomain.isBounded.measure_lt_top.ne
  have haff := isDirichletSolution_affine hBfin hdir (g.sgn j) (g.z (g.perm j) : ℝ)
  have hmv := g.isDirichletSolution_move (A' := st'.coeff ω') (F' := fun _ => 0)
    (s' := fun _ => 0)
    (b' := fun y' => g.sgn j * freeFill kit st.labels xW L (fun y => y j) (g.T.symm y') +
      (g.z (g.perm j) : ℝ))
    (Dg' := fun y' => matVecMul g.O (g.sgn j • DG (g.T.symm y')))
    (u' := fun y' => g.sgn j * u (g.T.symm y') + (g.z (g.perm j) : ℝ))
    (Du' := fun y' => matVecMul g.O (g.sgn j • Du (g.T.symm y')))
    (fun y => g.coeff_move hM y) (fun y => g.matVecMul_O_zero.symm) (fun y => rfl)
    (fun y => by simp only [Homeomorph.symm_apply_apply])
    (fun y => by simp only [Homeomorph.symm_apply_apply])
    (fun y => by simp only [Homeomorph.symm_apply_apply])
    (fun y => by simp only [Homeomorph.symm_apply_apply]) haff
  rw [g.image_cube] at hmv
  refine ⟨fun y' => g.sgn j * u (g.T.symm y') + (g.z (g.perm j) : ℝ),
    fun y' => matVecMul g.O (g.sgn j • Du (g.T.symm y')),
    ⟨fun y' => matVecMul g.O (g.sgn j • DG (g.T.symm y')), ?_⟩, ?_⟩
  · rw [hM.labels]
    have hae : ∀ᵐ x ∂(volume.restrict (cube (g.T xW) L)),
        g.sgn j * freeFill kit st.labels xW L (fun y => y j) (g.T.symm x) + (g.z (g.perm j) : ℝ) =
          freeFill kit (g.lab '' st.labels) (g.T xW) L (fun y' => y' (g.perm j)) x := by
      refine ae_restrict_of_ae ?_
      rw [g.ae_iff]
      filter_upwards [hfree] with y hy
      rw [Homeomorph.symm_apply_apply, hy]
    refine (isDirichletSolution_congr (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      hae (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)).mp ?_
    exact hmv
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [Homeomorph.symm_apply_apply]
    exact g.matVecMul_O_smul _ _

end IsotropicDrift.UpdateCovariance

end
