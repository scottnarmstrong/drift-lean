/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
import IsotropicDrift.Proofs.UpdateExistsNl.Core
import IsotropicDrift.Proofs.UpdateExistsNl.Flat
import IsotropicDrift.Proofs.UpdateExistsNl.LinFacts
import IsotropicDrift.Proofs.UpdateExistsNl.Context
import IsotropicDrift.Proofs.UpdateLinReg.Mask
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.UpdateNonlinear.PatchHypNl
import IsotropicDrift.Foundations.PatchA.Geometry

/-!
# Well-posedness of the update (`d.update`, Section 11) from the linear block

`update_exists_unique_of_inputs`: the statement `update_exists_unique` — under `𝒮(n)` the
relation `UpdateRel` has, on every realization of the realization space, a solution, unique up to
a.e. equality — from the existence and the a.e. uniqueness of the linear block of `IsUpdateData`
(`f_0`, the cutoffs, and for each substep `ν < n_sub` the trials, `∇·𝐉_ν`, the linear corrections
and `f_{ν+1}`; Section 11). The nonlinear step, generation by generation (Section 11),
is proved here, with `e.upd.linbd` and the regularity of the linear pair taken from the library
lemmas.

The hypothesis `h_lin` is the statement of the linear half (module `updex`,
`update_linear_exists_unique_run`), restricted to the conclusions about `f_ν` and the linear pair.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ}

/-- **Well-posedness of the update** (Section 11), from the linear block. -/
theorem update_exists_unique_of_inputs (hd : 3 ≤ d)
    (h_lin : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let σ : ℝ := run.sigma n
        let Pm : Set (PDE.Vec d) := (RepairCtx.ofRun p (good p kit run) run ω).mask n
        let st : State d := run.state n ω
        let Blk : UpdateData d → Prop := fun dat =>
          (dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n))) ∧
          (∀ ν ≤ nSub d, ∀ K : Set (PDE.Vec d), IsCompact K →
            VecMemLp (2 * d : ℕ) K (dat.f ν)) ∧
          (∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
            PDE.HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i)) ∧
          (∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
            PDE.HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z)
              (dat.deta ν z)) ∧
          (∀ ν < (nSub d),
            (∀ z : Fin d → ℤ,
              let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
              IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
                (dat.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
              ∀ K : Set (PDE.Vec d), IsCompact K → K ⊆ B →
                VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) ∧
            IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) ∧
            (∀ K : Set (PDE.Vec d), IsCompact K →
              VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
              MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
            (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
              (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
              (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D)
              (dat.lin ν D)) ∧
            (dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
              (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
                  capTheta p dat n σ Pm st ω ν z) • dat.f ν x +
                gNu p kit dat n σ Pm st ω ν x +
                ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)))
        (∃ dat : UpdateData d, Blk dat) ∧
          ∀ dat dat' : UpdateData d, Blk dat → Blk dat' →
            (∀ ν ≤ nSub d, dat.f ν =ᵐ[volume] dat'.f ν) ∧
            rhoLin p dat n σ Pm st ω =ᵐ[volume] rhoLin p dat' n σ Pm st ω ∧
            hLin p kit dat n σ Pm st ω =ᵐ[volume] hLin p kit dat' n σ Pm st ω) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
          UpdateRel p kit n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω upd f ∧
          ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω upd' f' →
            upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
            upd'.drho =ᵐ[volume] upd.drho ∧
            (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
            ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν := by
  intro κ
  obtain ⟨Ca, Cb, hctx⟩ := nlx_context hd κ
  have hfacts := nlx_lin_facts hd κ
  have hgeo := BAt.of_hierarchy (patch_geom hd κ)
  have hlin : BAt d _ := h_lin κ
  refine BAt.mono (((hlin.and hctx).and hfacts).and hgeo) ?_
  intro K E α S η ⟨⟨⟨hlin, hctx⟩, hfacts⟩, hgeo⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale
    hsym kit hkit run n hrun hIH ω hω
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨⟨dat₀, h1, h2, h3, h4, h5⟩, huniq⟩ := hlin Lam hLam hLamη Ω P a bs henv hstat hell
    hscale hsym kit hkit run n hrun hIH ω hω
  have hH := (hIH.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  have hm := measurableSet_mask (RepairCtx.ofRun p (good p kit run) run ω) n
  have X := hctx Lam hLam hLamη kit hkit n (run.sigma n)
    ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω hH hω hrep hρ hH3
  have hG := hgeo E η Lam n (run.state n ω).labels hH
  -- the facts of the linear pair, from the nonlinear block at the flattened realization
  have hball : ∀ D ∈ holes p (run.state n ω).labels,
      volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤ := fun D hD =>
    (nlIsBounded_eBall D.rootCenter (by
      have := (hG D hD 2 (Or.inr rfl)).radius_pos D hD
      linarith only [this])).measure_lt_top.ne
  have hLF : ∀ dat : UpdateData d,
      (∃ (R : ℕ → Vec d → ℝ) (H : ℕ → Vec d → Mat d) (N : ℕ → Hole d → PatchOut d),
        IsUpdateData p kit { dat with rhoSeq := R, hSeq := H, nl := N } n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) (nlxFlat p n ω)) →
      NlxLinFacts p kit dat n (run.sigma n)
        ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω := by
    rintro dat ⟨R, H, N, hflat⟩
    exact hfacts Lam hLam hLamη kit hkit { dat with rhoSeq := R, hSeq := H, nl := N } n
      (run.sigma n) _ (run.state n ω) ω hH hω hIH.h3_sigma hm hrep hρ hskew hH3 hflat
  have flatOf := fun dat : UpdateData d => nlx_flat_isUpdateData (p := p) (kit := kit)
    (dat := dat) (n := n) (σ := run.sigma n)
    (Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n)
    (st := run.state n ω) (ω := ω) (κ := κ) (fun D hD => hG D hD 2 (Or.inr rfl))
  obtain ⟨upd, f, hrel⟩ := X.updateRel_exists hd h1 h2 h3 h4 h5
    (hLF dat₀ (flatOf dat₀ h1 h2 h3 h4 h5 hball))
  refine ⟨upd, f, hrel, fun upd' f' hrel' => ?_⟩
  refine X.updateRel_unique hd (fun dat hdat => ?_) (fun dat dat' hdat hdat' => ?_) hrel hrel'
  · exact hLF dat (flatOf dat hdat.1 hdat.2.1 hdat.2.2.1 hdat.2.2.2.1 hdat.2.2.2.2.1 hball)
  · exact huniq dat dat' ⟨hdat.1, hdat.2.1, hdat.2.2.1, hdat.2.2.2.1, hdat.2.2.2.2.1⟩
      ⟨hdat'.1, hdat'.2.1, hdat'.2.2.1, hdat'.2.2.2.1, hdat'.2.2.2.2.1⟩

end IsotropicDrift.Construction

end
