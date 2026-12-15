/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAClose.ContrTest
public import IsotropicDrift.Proofs.UpdateAClose.SubstepTest
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Proofs.UpdateMaskLocal.Main
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.Excess.PrefixAlgebra

/-!
# The stage test is determined by its inputs (Section 11)

Deterministic form of the locality of `𝒯_n(z)` on a run with the induction prefix: two
realizations of the realization space whose inputs of the tests agree where the tests read them
have the same stage test. The inputs are the stopped status and the coefficient `a_n^{∂V}` on the
tiles of the contraction test, and, for the cells carrying a nonzero weight in some weight family
of the substep `ν`, the mask `𝒫_n^-` on `2W`, the residual `f_ν`, the coefficient `a_n`, and the
free fill of `y ↦ y_j` on `2W`. The existence of the cell masses (the cell solutions) is proved.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateAClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

theorem aclose_stageTest_congr (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      ∀ z : Fin d → ℤ,
      (∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ∀ j ∈ contrTiles p n,
          (IsStopped p run n (good p kit run n) (latticePoint y + contrSide p n • latticePoint j) ω ↔
            IsStopped p run n (good p kit run n)
              (latticePoint y + contrSide p n • latticePoint j) ω')) →
      (∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ∀ j ∈ contrTiles p n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∈ cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n) →
          cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
              (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) x =
            cubeCoeff p.K (holes p (run.state n ω').labels) (run.state n ω') ω' (run.sigma n)
              (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) x) →
      (∀ ν < nSub d, ∀ a : (Fin d → ℤ) → PDE.Vec d,
        (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) → ∀ k, a k ≠ 0 →
          cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩
              (RepairCtx.ofRun p (good p kit run) run ω).mask n =
            cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩
              (RepairCtx.ofRun p (good p kit run) run ω').mask n ∧
          run.subResid n ω ν =ᵐ[volume.restrict
            (eBall (cellCenter p n z k) (3 * substepScale p n ν))] run.subResid n ω' ν ∧
          run.subResid n ω ν =ᵐ[volume.restrict
            (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))] run.subResid n ω' ν ∧
          (run.state n ω).coeff ω =ᵐ[volume.restrict
            (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))] (run.state n ω').coeff ω' ∧
          ∀ j : Fin d,
            freeFill kit (run.state n ω).labels (cellCenter p n z k) (2 * p.rShifted (n + 1))
                (fun y => y j) =
              freeFill kit (run.state n ω').labels (cellCenter p n z k)
                (2 * p.rShifted (n + 1)) (fun y => y j)) →
      (stageTest p kit run n z ω ↔ stageTest p kit run n z ω') := by
  intro κ
  obtain ⟨C, -, hsol⟩ := UpdateCells.cell_solution_exists_unique hd κ
  refine eventuallyDim_mono ?_ hsol
  intro K E h α hα hαd
  have hS := h α hα hαd
  unfold EventuallyScales at hS ⊢
  filter_upwards [hS] with m hS
  filter_upwards [hS] with η hS
  intro S hSm Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsc hsy kit hk
  have hsolP := hS S hSm Lam hL1 hL2 kit hk
  intro run n hrun hind ω ω' hω hω' z hstop hcoeff hcell
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hkitpart : kit.partition = κ.partition := hk.2.2.2.2.2.2.2.2
  have hH : 0 < p.rShifted (n + 1) := UpdateConcentration.rShifted_pos p (n + 1)
  have hind' := hind n le_rfl
  have hex (ω : Realization d) (hω : InRealizationSpace p.Lam ω) (ν : ℕ) (k : Fin d → ℤ) :
      ∃ Y, IsCellMass p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
        (run.state n ω) ω (run.subResid n ω ν) (cellCenter p n z k) Y := by
    obtain ⟨hadm, -⟩ := hind'.h2 ω hω
    obtain ⟨-, -, hρ, hskew, -⟩ := hind'.h3 ω hω
    have hrep := hrun.state_representative n le_rfl ω
    exact aclose_exists_isCellMass p kit n ν _ _ ω _ _ fun j =>
      (hsolP n (run.state n ω) ω (cellCenter p n z k) hadm hω hrep hρ hskew j).1
  have hmask (ω : Realization d) :
      (RepairCtx.ofRun p (fun j w ω' => if h : j ≤ n then good p kit run j w ω' else False)
        run ω).mask n = (RepairCtx.ofRun p (good p kit run) run ω).mask n :=
    maskLoc_substepAt_mask_eq p kit run n ω
  unfold stageTest
  refine and_congr (aclose_contrTest_congr p run n _ z hstop hcoeff) ?_
  refine forall_congr' fun ν => imp_congr_right fun hν => ?_
  unfold substepAt
  rw [hmask ω, hmask ω']
  exact aclose_substepTest_congr p kit κ.partition_spec hkitpart n ν z hH (hex ω hω ν)
    (hex ω' hω' ν) (hcell ν hν)

end IsotropicDrift.UpdateAClose

end
