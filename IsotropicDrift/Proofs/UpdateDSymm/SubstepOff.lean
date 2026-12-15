/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.OffMask
public import IsotropicDrift.Proofs.UpdateDSymm.CellMove
public import IsotropicDrift.Proofs.UpdateCovarianceClose.StageMove
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.RecordsBuild.Stages
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The substep tests off the realization space commute with the motions (Section 11, Section 13)

`substepAt_iff_off`: for two realizations outside the realization space, one the other moved by a
motion `g` at every stage `≤ n` of the run, the substep test `𝒯^sub_{n,ν}(g z)` at the moved one
holds iff `𝒯^sub_{n,ν}(z)` holds at the other. Off the space the states of the run are initial, the
residuals `f_ν` vanish almost everywhere (the hypothesis of the third clause of `update_d`), the mask
moves by `mask_move_of_off`, and the cell solutions move by `cell_move_det` (the empty hierarchy is
admissible).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

theorem actVec_ae_zero (g : UpdCovMotion d) {f : Vec d → Vec d} (h : f =ᵐ[volume] 0) :
    actVec g.O g.z f =ᵐ[volume] 0 := by
  refine (g.ae_iff (fun x => actVec g.O g.z f x = (0 : Vec d → Vec d) x)).mpr ?_
  filter_upwards [h] with y hy
  rw [g.actVec_T, hy]
  exact g.matVecMul_O_zero

theorem substepAt_iff_off (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
      ∀ (g : UpdCovMotion d) (ω ω' : Realization d), ¬ InRealizationSpace p.Lam ω →
        ¬ InRealizationSpace p.Lam ω' → (∀ h ≤ n, RunMoved p kit run h g ω ω') →
        ∀ ν z, (substepAt p kit run n ν (fun j _ => good p kit run j) (g.lat z) ω' ↔
          substepAt p kit run n ν (fun j _ => good p kit run j) z ω) := by
  intro κ
  have h3 : BAt d _ := (forConstructionsK_of_forParamsK (cell_move_det hd)) κ
  refine BAt.mono h3 ?_
  intro K E α S η hcell Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun
    _ hoff g ω ω' hω hω' hMall ν z
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hcell' := hcell Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hΦ : ∀ x y : PDE.Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
      kit.mollifier x = kit.mollifier y := by
    rw [hkit.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec.2.1
  have hπ : ∀ (g : UpdCovMotion d) (x : PDE.Vec d),
      kit.partition (matVecMul g.O x) = kit.partition x := by
    intro g x
    rw [hkit.2.2.2.2.2.2.2.2]
    exact κ.partition_spec.2.1 g.O g.signed x
  have fwd : ∀ (g : UpdCovMotion d) (ω ω' : Realization d), ¬ InRealizationSpace p.Lam ω →
      ¬ InRealizationSpace p.Lam ω' → (∀ h ≤ n, RunMoved p kit run h g ω ω') → ∀ z : Fin d → ℤ,
      substepAt p kit run n ν (fun j _ => good p kit run j) z ω →
      substepAt p kit run n ν (fun j _ => good p kit run j) (g.lat z) ω' := by
    intro g ω ω' hω hω' hM z h
    have hadm : ∀ ω₀ : Realization d, ¬ InRealizationSpace p.Lam ω₀ →
        IsAdmissibleHierarchy p.S n (run.state n ω₀).labels := fun ω₀ h₀ => by
      rw [state_eq_initial_of_off hrun h₀ le_rfl]
      exact isAdmissibleHierarchy_empty p.S n
    have hf : run.subResid n ω' ν =ᵐ[volume] actVec g.O g.z (run.subResid n ω ν) :=
      (hoff ω' hω' ν).trans (actVec_ae_zero g (hoff ω hω ν)).symm
    have hMn := hM n le_rfl
    exact substepAt_move p kit run n ν g hΦ (hπ g) (mask_move_of_off hrun hω hω' hM) hf
      (fun xW j u Du hc => hcell' n g (run.state n ω) (run.state n ω') ω ω' (hadm ω hω)
        (hadm ω' hω') ⟨hMn.a, hMn.b, hMn.labels, hMn.rho, hMn.h⟩ xW j u Du hc) z h
  refine ⟨fun h => ?_, fwd g ω ω' hω hω' hMall z⟩
  have := fwd g.inv ω' ω hω' hω (fun h hh => (hMall h hh).inv) (g.lat z) h
  rwa [g.inv_lat_lat] at this

end IsotropicDrift.Construction

end
