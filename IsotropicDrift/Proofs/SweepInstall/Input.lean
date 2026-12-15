/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.SweepInstall.Cutoff
import IsotropicDrift.Proofs.SweepInstall.Geometry
import IsotropicDrift.Proofs.SweepInstall.Components
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.SweepInstall.CurrentInput
import IsotropicDrift.Proofs.SweepInstall.ActiveUnion
import IsotropicDrift.Proofs.SweepInstall.WeakGradUnique
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Consequence (f): the installation currents satisfy the sweep input (Section 13)

For every installation witness of an admitted group, `𝐉_γ = (a'_t)ᵗ ∇u_γ + u_γ θ_γ e'_t` satisfies
`SweepInput` for the inward case with `B = B_{1.50 R}(x_γ)`, `B' = B_{1.8 R}(x_γ)` and the canonical
active union (`L^{2d}` and divergence free in `B'` by the unit equation, components of `𝒰_t` through
`B̄` inside `B_{1.51 R}` by `repair_cutoffs_sweep`); the cutoff gradient of the witness has the printed
bound and vanishes on the balls `B_{4 r̂_β}(x_β)`; the combined factors are trivial off the repair balls.
-/

public section

open PDE MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem forParameters_lam_and {Ψ : ConstructionParams d → Prop} (h : ForParameters Ψ) :
    ForParameters fun p => 1 ≤ p.Lam ∧ Ψ p := by
  unfold ForParameters EventuallyDim EventuallyScales at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam hL1 hL2
  exact ⟨hL1, h S hS Lam hL1 hL2⟩

private theorem forConstructionsK_of_forParameters {Ψ : ConstructionParams d → Prop}
    (h : ForParameters Ψ) : ForConstructionsK fun p _ _ _ _ _ => Ψ p := by
  intro κ
  unfold ForParameters EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam hL1 hL2 Ω _ P _ a bs _ _ _ _ _ _ _
  exact h S hS Lam hL1 hL2

private theorem eBall_mono' {z : Vec d} {r s : ℝ} (h : r ≤ s) : eBall z r ⊆ eBall z s :=
  fun _ hx => lt_of_lt_of_le (show _ < _ from hx) h

/-- **Consequence (f), application of the inward sweep** (Section 13): the statement.
The regularity of the updated pair comes from `updateStepRel` (`UpdateRel`: continuous
representatives with weak gradients in `L^{2d}` on bounded sets) and the realization space, and the
unit equation, the regularity of `u_γ` and the cutoff gradient from `IsWitness`. -/
theorem installation_sweep_input (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      let c := RepairCtx.ofRun p (good p kit run) run ω
      let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
      (∀ γ ∈ c.admitted n,
        (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) ∧
        ∀ w, c.IsWitness n γ w →
          let J := c.current n γ w
          let dom := SweepDomain.inward (1.8 * γ.radius)
          SweepInput Us Vs γ.center (1.50 * γ.radius) dom
            (activeUnion Us Vs γ.center (1.50 * γ.radius) dom J) J ∧
          (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹) ∧
          ∀ β ∈ (c.st n).labels,
            ∀ᵐ x ∂volume.restrict (eBall β.center (4 * (cRad d * β.radius))), w.dzeta x = 0) ∧
      ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
        ∀ x, (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
          c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0 := by
  refine ForConstructionsK.mono (forConstructionsK_of_forParameters (forParameters_lam_and
    (forParameters_imp₂ repair_cutoffs_sweep sweepInstall_geometry
      (fun _ => And.intro)))) ?_
  intro p kit Ω _ P X hmain run n hn hrun hI hupd ω hω
  obtain ⟨hΛ, hcut, hgeo⟩ := hmain
  intro c Us Vs
  have hH := (hI n le_rfl).h2 ω hω
  have hrep : (c.upd n).IsRepresentative := (hupd ω hω).1
  obtain ⟨-, hγcut⟩ := hcut c rfl n hn hH.1 hH.2
  obtain ⟨-, -, -, hgeoγ⟩ := hgeo c rfl n hn hH.1 hH.2
  refine ⟨fun γ hγ => ?_, fun w hw x hx => ?_⟩
  · obtain ⟨-, -, ⟨Dζ, hmem, hweak, hbound, hvanish⟩, -, hcomp⟩ := hγcut γ hγ
    obtain ⟨hγpos, -, -, -, -, hfin, hαpos⟩ := hgeoγ γ hγ
    refine ⟨⟨Dζ, hmem, hweak⟩, fun w hw => ?_⟩
    have hweq : ∀ᵐ x ∂(volume : Measure (Vec d)), w.dzeta x = Dζ x :=
      hasWeakGradient_ae_unique hw.2.2.2.1 hmem hw.2.2.2.2 hweak
    have hρρ' : 1.50 * γ.radius < 1.8 * γ.radius := by linarith only [hγpos]
    have hcomp' : ∀ x ∈ ballsSet Vs ∩ closure (eBall γ.center (1.50 * γ.radius)),
        connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.8 * γ.radius) :=
      fun x hx => (hcomp x hx).trans (eBall_mono' (by linarith only [hγpos]))
    have hJ := current_memLp c n γ w hΛ hω hrep hw hγpos hfin (fun α hα => (hαpos α hα).le)
    have hdiv := current_isDivFreeOn c n γ w (by omega) hΛ hω hrep hw hγpos hfin
      (fun α hα => (hαpos α hα).le)
    refine ⟨⟨⟨by linarith only [hγpos], hJ, hdiv, hρρ', hcomp'⟩,
      isActiveUnion_activeUnion_inward hρρ' hcomp' hJ, fun h => SweepDomain.noConfusion h⟩, ?_, ?_⟩
    · filter_upwards [hweq, hbound] with x h1 h2
      rw [h1]
      rwa [one_div] at h2
    · intro β hβ
      filter_upwards [ae_restrict_of_ae hweq, hvanish β hβ] with x h1 h2
      rw [h1]
      simpa using h2
  · constructor
    · exact finprod_mem_eq_one_of_forall_eq_one fun γ hγ => by
        simp only [RepairCtx.gGroup, hx γ hγ, ↓reduceIte]
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => ?_
      obtain ⟨hγpos, -⟩ := hgeoγ γ hγ
      have hnot : x ∉ eBall γ.center (1.50 * γ.radius) := fun hmem =>
        hx γ hγ (eBall_mono' (by linarith only [hγpos]) hmem)
      simp only [RepairCtx.haddGroup, hnot, ↓reduceIte]

end IsotropicDrift.Construction

end
