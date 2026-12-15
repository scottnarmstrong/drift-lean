/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.StepUnique
public import IsotropicDrift.Proofs.UpdateExists.LinPatchUnique
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Uniqueness of the linear block of `IsUpdateData` (Section 11)

Two data satisfying `UpdateLinearBlock` have a.e. equal `f_ν`, and for each substep a.e. equal
trials, thresholds, currents, divergences, forcings and linear corrections.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem UpdateLinearBlock.substep {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d}
    {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (h : UpdateLinearBlock p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    SubstepClause p kit dat n σ Pm st ω ν := by
  obtain ⟨a, b, c, e, f⟩ := h.2.2.2.2 ν hν
  exact ⟨⟨a, b, c, e⟩, f⟩

/-- **Uniqueness of the linear block of `IsUpdateData`** (Section 11): two data satisfying the
linear block have a.e. equal `f_ν` (`ν ≤ n_sub`) and, for each substep `ν < n_sub`, a.e. equal
trials, `ϑ_z`, currents, divergences, forcings, linear corrections and `f_{ν+1}`. -/
theorem update_linear_unique (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d) (dat dat' : UpdateData d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      UpdateLinearBlock p kit dat n σ Pm st ω → UpdateLinearBlock p kit dat' n σ Pm st ω →
      (∀ ν ≤ nSub d, dat.f ν =ᵐ[volume] dat'.f ν) ∧
      ∀ ν < nSub d, SliceAE p kit dat dat' n σ Pm st ω ν := by
  refine trialClose_forParamsK_of_hierarchy (linPatch_unique hd)
    (Ψ₂ := fun κ K α T => UpdateStepUniqueSpec κ K α T) ?_ ?_
  · intro κ
    obtain ⟨c₂, h0, H⟩ := update_step_unique hd κ
    have hc : ForHierarchyScales d fun K _ _ => 4 * K.cEff ≤ c₂ :=
      eventuallyDim_mono (fun K E h α hα hαd =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => by
          linarith only [h.1]) (eventuallyDim_of_cEff_cShell (d := d) (c := c₂ / 4) (s := 0)
            (by positivity))
    refine ForHierarchyScales.mono (ForHierarchyScales.and H hc) ?_
    intro K α T ⟨hH, hcE⟩
    exact hH hcE
  · intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hlinU hstep n σ Pm st ω dat dat' hH hω hσ hPm hrep
      hρ hskew hH3 hG1 hG2 hG3 hb hb'
    have key : ∀ N ≤ nSub d, dat.f N =ᵐ[volume] dat'.f N ∧ ∀ ν < N,
        SliceAE (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit dat dat' n σ Pm st ω ν := by
      intro N
      induction N with
      | zero =>
        intro _
        refine ⟨hb.1.trans hb'.1.symm, fun ν hν => absurd hν (Nat.not_lt_zero _)⟩
      | succ N ih =>
        intro hN
        obtain ⟨hf, hν⟩ := ih (by omega)
        have hsl := hstep E η Lam kit n σ Pm st ω dat dat' N hkit hH hω hΛ1 hΛ hσ hPm hrep hρ
          hskew hH3 hG1 hG2 hG3 (hlinU n Pm st ω hH hω hrep hρ hskew hH3) hb.2.2.1 hb'.2.2.1
          (hb.2.2.2.1 N (by omega)) (hb'.2.2.2.1 N (by omega)) (hb.2.1 N (by omega))
          (hb'.2.1 N (by omega)) hf (hb.substep (by omega)) (hb'.substep (by omega))
        refine ⟨hsl.fNext, fun ν hν' => ?_⟩
        by_cases hνN : ν = N
        · subst hνN; exact hsl
        · exact hν ν (by omega)
    obtain ⟨-, hall⟩ := key (nSub d) le_rfl
    refine ⟨fun ν hν => ?_, hall⟩
    obtain ⟨hf, -⟩ := key ν hν
    exact hf

end IsotropicDrift.Construction

end
