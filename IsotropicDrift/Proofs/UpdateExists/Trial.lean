/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Proofs.UpdateTrialClose.Representative
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.EnlargementConsequences

/-!
# Existence of the trials with continuous values (Section 11)

For `f ∈ L^{2d}_loc`, the zero-data Dirichlet problem on `B_{6S}(z)` has a solution with
`∇φ ∈ L^{2d}` on the compact subsets of the ball and `φ` continuous on the ball (Morrey).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The trials exist** (Section 11), with continuous values on the ball: for `f ∈ L^{2d}_loc`,
every `z` and `ν` there are `φ`, `dφ` solving the trial problem on `B_{6 s_{ν+1}}(z)`, `∇φ ∈ L^{2d}`
on the compact subsets of the ball, `φ` continuous on the ball. -/
theorem update_trial_exists (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
    ForHierarchyScales d fun K α T => 4 * K.cEff ≤ c₂ →
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∀ (f : Vec d → Vec d), (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc f) →
      ∀ (ν : ℕ) (z : Fin d → ℤ),
        ∃ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
          IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
            (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ ∧
          (∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
            VecMemLp (2 * d : ℕ) Kc dφ) ∧
          ContinuousOn φ (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  obtain ⟨c₂, h0, -, H⟩ := trial_solve_substep hd
  refine ⟨c₂, h0, ?_⟩
  apply ForHierarchyScales.mono (removed_subset_holes hd)
  intro K α T hrem hcE E η Λ n σ Pm st ω
  dsimp only
  intro hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 f hf ν z
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hUholes : removedSet p n st.labels ⊆ holeUnion p st :=
    (hrem n st.labels hH).1.trans (hrem n st.labels hH).2
  obtain ⟨⟨φ, dφ, hsol, hloc⟩, -⟩ := H p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
    hUholes hG1 hG2 hG3 f hf ν z
  have hB : IsOpen (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) :=
    Foundations.HarnackCore.isOpen_eBall _ (by
      have := substepScale_pos p n (ν + 1)
      positivity)
  obtain ⟨v, hv, hvc⟩ := trialClose_exists_continuousOn_of_dirichlet (by omega) hB hsol hloc
  exact ⟨v, dφ, trialClose_isDirichletSolution_congr_value hsol (ae_restrict_of_ae hv), hloc, hvc⟩

/-- **The trials are unique almost everywhere** (Section 11): two solutions of the trial problem
with a.e. equal fluxes `f =ᵐ f'` have a.e. equal values and gradients on `B_{6S}(z)`. -/
theorem update_trial_unique (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
    ForHierarchyScales d fun K α T => 4 * K.cEff ≤ c₂ →
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∀ (f f' : Vec d → Vec d), (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc f) →
      f =ᵐ[volume] f' →
      ∀ (ν : ℕ) (z : Fin d → ℤ) (φ φ' : Vec d → ℝ) (dφ dφ' : Vec d → Vec d),
        IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f'
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
        φ =ᵐ[volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] φ' ∧
        dφ =ᵐ[volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] dφ' := by
  obtain ⟨c₂, h0, -, H⟩ := trial_solve_substep hd
  refine ⟨c₂, h0, ?_⟩
  apply ForHierarchyScales.mono (removed_subset_holes hd)
  intro K α T hrem hcE E η Λ n σ Pm st ω
  dsimp only
  intro hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 f f' hf hff ν z φ φ' dφ dφ' hsol hsol'
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hUholes : removedSet p n st.labels ⊆ holeUnion p st :=
    (hrem n st.labels hH).1.trans (hrem n st.labels hH).2
  obtain ⟨-, huniq⟩ := H p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
    hUholes hG1 hG2 hG3 f hf ν z
  exact huniq φ φ' dφ dφ' hsol
    (Foundations.PatchB.isDirichletSolution_congr_flux hsol' (ae_restrict_of_ae hff.symm))

end IsotropicDrift.Construction

end
