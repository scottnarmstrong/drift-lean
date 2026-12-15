/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.ChiUnique
public import IsotropicDrift.Proofs.UpdateExists.Run
public import IsotropicDrift.Proofs.UpdateExists.PrefixUtil
import IsotropicDrift.Proofs.UpdateExists.Mask
import IsotropicDrift.Proofs.UpdateLifts.MaskGeometry
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Well-posedness of `d.update`, the linear half (Section 11)

* `update_linear_exists` (`Recursion`), `update_linear_exists_run`: existence of a datum satisfying
  the linear block `UpdateLinearBlock` of `IsUpdateData`;
* `update_linear_unique_pair`: two data satisfying it have a.e. equal `f_ν`, trials, `ϑ_z`,
  currents, divergences, forcings, linear corrections, `χ_lin`, `ρ`, `h`;
* `update_linear_exists_unique_run`: both, along a run.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}


/-- The a.e. determination of the linear block: `f_ν`, the objects of every substep and the linear
pair `(ρ, h) = (χ_lin ρ_n, …)`. -/
structure LinearAE (p : ConstructionParams d) (kit : Kit d) (dat dat' : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) : Prop where
  f : ∀ ν ≤ nSub d, dat.f ν =ᵐ[volume] dat'.f ν
  slice : ∀ ν < nSub d, SliceAE p kit dat dat' n σ Pm st ω ν
  chi : chiLin p dat n σ Pm st ω =ᵐ[volume] chiLin p dat' n σ Pm st ω
  rho : rhoLin p dat n σ Pm st ω =ᵐ[volume] rhoLin p dat' n σ Pm st ω
  h : hLin p kit dat n σ Pm st ω =ᵐ[volume] hLin p kit dat' n σ Pm st ω

/-- **Uniqueness of the linear block of `IsUpdateData`** (Section 11). -/
theorem update_linear_unique_pair (hd : 3 ≤ d) :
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
      LinearAE p kit dat dat' n σ Pm st ω := by
  refine trialClose_forParamsK_of_hierarchy (update_linear_unique hd)
    (Ψ₂ := fun _ K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun _ => updRes_geometry hd) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit huniq hgeo n σ Pm st ω dat dat' hH hω hσ hPm hrep hρ
    hskew hH3 hG1 hG2 hG3 hb hb'
  obtain ⟨hf, hslice⟩ := huniq n σ Pm st ω dat dat' hH hω hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 hb
    hb'
  have hG := hgeo E η Lam n st hH
  exact ⟨hf, hslice, chiLin_ae_congr hG hslice, rhoLin_ae_congr hG hslice,
    hLin_ae_congr hG hslice⟩

/-- **The linear block of `IsUpdateData` is well posed along a run** (Section 11): existence and
a.e. uniqueness. -/
theorem update_linear_exists_unique_run (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        (∃ dat : UpdateData d, UpdateLinearBlock p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) ∧
        ∀ dat dat' : UpdateData d,
          UpdateLinearBlock p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          UpdateLinearBlock p kit dat' n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          LinearAE p kit dat dat' n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω := by
  have h₀ : ForParameters fun p : ConstructionParams d => ∀ (c : RepairCtx d) (n : ℕ),
      c.p = p → IsAdmissibleHierarchy p.S n (c.st n).labels →
      IsOpen (c.mask n) ∧
      (∀ D ∈ holes c.p (c.st n).labels, ¬ Disjoint D.carrier (c.mask n) →
        D.carrier ⊆ c.mask n) ∧
      LocallyFinite (fun D : ↥(holes c.p (c.st n).labels) => D.1.carrier) ∧
      (∀ D ∈ holes c.p (c.st n).labels, Disjoint D.carrier (c.mask n) →
        ∀ z ∈ closure (c.mask n), z ∉ closure D.carrier) := by
    refine forParameters_imp (ForHierarchyScales.and (mask_isOpen hd) (mask_geometry hd)).toParameters
      ?_
    intro p ⟨hopen, hgeo⟩ c n hc hH
    exact ⟨hopen p.E p.η p.Lam c n hc hH, hgeo p.E p.η p.Lam c n hc hH⟩
  refine ForConstructionsK.mono (UpdateCleanCell.forConstructionsK_of_forParameters_forParamsK h₀
    (linb_forParamsK_and_indep (update_linear_exists hd) (update_linear_unique_pair hd))) ?_
  intro p kit Ω _ P X ⟨h0, h1, h2⟩ run n hrun hIH ω hω
  have hH := (hIH.h2 ω hω).1
  obtain ⟨hopen, hG1, hG2, hG3⟩ := h0 (RepairCtx.ofRun p (good p kit run) run ω) n rfl hH
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  refine ⟨h1 n (run.sigma n) _ (run.state n ω) ω hH hω hIH.h3_sigma hopen.measurableSet
    (hrun.state_representative n le_rfl ω) hρ hskew hH3 hG1 hG2 hG3, fun dat dat' hb hb' => ?_⟩
  exact h2 n (run.sigma n) _ (run.state n ω) ω dat dat' hH hω hIH.h3_sigma hopen.measurableSet
    (hrun.state_representative n le_rfl ω) hρ hskew hH3 hG1 hG2 hG3 hb hb'

end IsotropicDrift.Construction

end
