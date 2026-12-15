/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal

/-!
# The lift applies to the trial currents (Section 11)

For a component `i ∈ I_z` of the old obstacle and the capped current `𝐪_z` of a trial: the test of
`∇·𝐪_z = 0` with `λ_i` gives `∫_{A_i ∖ 𝒦_n} ∇λ_i · 𝐪_z = 0`, the datum `∇λ_i · 𝐪_z` is in
`L^{2d}(A_i ∖ 𝒦_n)`, and `b_i ≥ r_{k_i-1}^{2.1τ} r_{k_i-9}`, `|A_i ∩ V_ext| > 0` give the
hypotheses of `p.clearing(i)` (`ClearHyp`).
-/

public section

open MeasureTheory Set
open PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The lift applies** (Section 11). For `i ∈ I_z` and a trial `φ*_z` on `B_{6S}(z)` with
`f_ν ∈ L^{2d}_loc`, `∇φ*_z ∈ L^{2d}` on compact subsets of the ball, and the cutoff `λ_i` with
its weak gradient: `ClearHyp` holds for the old obstacle, the datum `∇λ_i · 𝐪_z` is in
`ClearDomain` (`L^{2d}(A ∖ K)`, mean zero), in particular `∫_{A ∖ K} ∇λ_i · 𝐪_z = 0`. -/
theorem trial_lift_domain (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
      (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f ν)) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      (∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ B → VecMemLp (2 * d : ℕ) Kc (dat.dphi ν z)) →
      ∀ i ∈ annIndex p st S z,
        ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
        ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
          (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)) ∧
        ∫ x in clearA i.center i.radius \ obstacleSet (oldBalls p st.labels),
          vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x) = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (update_partition_scale_margins hd) (update_lift_clearDomain hd)))
  intro K α T ⟨hclear, hscale, hdomain⟩ E η Λ dat n σ Pm st ω ν z
  dsimp only
  intro hH hω hΛ hσ hPm hrep hρ hskew hD hf htrial hdφ i hi
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hσpos : 0 < σ := by
    have := K.cEff_le
    linarith only [(abs_le.mp hσ).1, this]
  have hq := trialQ_vecMemLp_ball (p := p) hω hΛ hσpos hPm hrep hρ hskew dat n ν z hf hdφ
  obtain ⟨_, _, _, hroot⟩ := hscale E η Λ n st hH ν
  have hdom := hdomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1
    (hD i hi.1).1 (hD i hi.1).2 hq htrial
  exact ⟨hclear E η Λ n st hH i hi.1, hdom, hdom.2⟩

end IsotropicDrift.Construction

end
