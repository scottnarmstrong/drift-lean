/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateGauge.Final
public import IsotropicDrift.Proofs.UpdateResidual.Statements
import IsotropicDrift.Proofs.UpdateGauge.Statements
import IsotropicDrift.Proofs.UpdateGauge.ZeroOnPassing
import IsotropicDrift.Proofs.UpdateTrialClose.Premises
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix

/-!
# `p.update`, Step 1, with `l.patch`(a) discharged

Section 11. The identities of `UpdateResidual` and `UpdateGauge` which assume the
clauses of `l.patch`(a) for the linear corrections, restated in the prefix `ForParamsK` for a
run of `d.update` with a measurable mask on a stage satisfying `𝒮(n)`(H3). The clauses of
`l.patch`(a), the specifications of the kit, the standing assumptions of Section 8 and the
integrability of the trial currents are supplied by `trialClose_update_premises`.

The clauses of `l.patch`(a), (b) for the nonlinear corrections (`NlPatchClauses`) and the
regularity of the linear pair (`UpdResLinReg`) remain premises of the three results of
`UpdateGauge`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **`p.update`**: `Δχ_ν` and `Δh_ν` have locally integrable weak gradients (Section 11); this is
`p_update_residual_substep_gradients` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_substep_gradients (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d,
      ∃ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ ∧
          ∀ k, LocallyIntegrable (fun x => Dχ x k) volume) ∧
        ∀ i j, HasWeakGradientOn univ
            (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j) ∧
          ∀ k, LocallyIntegrable (fun x => DH i j x k) volume := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_substep_gradients hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  intro ν hν
  refine horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq ν hν fun D hD => ?_
  obtain ⟨Dw, DP, h1, h2, h3, h4, h5, -⟩ := hlin ν hν D hD
  exact ⟨Dw, DP, h1, h2, h3, h4, h5⟩

/-- **`p.update`**: `a_nᵗ∇Δχ_ν - ∇·Δh_ν = f_{ν+1} - f_ν` a.e. on `E'` (Section 11); this is
`p_update_residual_substep_offHoles` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_substep_offHoles (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d,
      ∀ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ →
        (∀ k, LocallyIntegrable (fun x => Dχ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j)) →
        (∀ i j k, LocallyIntegrable (fun x => DH i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          matTVec (st.coeff ω x) (Dχ x) - colDiv DH x = dat.f (ν + 1) x - dat.f ν x := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_substep_offHoles hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  intro ν hν
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq ν hν (hlin ν hν)

/-- **`p.update`**: `a_nᵗ∇Δχ_ν - ∇·Δh_ν = 0` a.e. on every selected hole (Section 11); this is
`p_update_residual_substep_onHole` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_substep_onHole (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d,
      ∀ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ →
        (∀ k, LocallyIntegrable (fun x => Dχ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j)) →
        (∀ i j k, LocallyIntegrable (fun x => DH i j x k) volume) →
        ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
          matTVec (st.coeff ω x) (Dχ x) - colDiv DH x = 0 := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_substep_onHole hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  intro ν hν
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq ν hν (hlin ν hν)

/-- **`p.update`**: the linear pair has locally integrable weak gradients (Section 11); this is
`p_update_residual_linear_gradients` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_linear_gradients (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ ∧
          ∀ k, LocallyIntegrable (fun x => Dρ x k) volume) ∧
        ∀ i j, HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j) ∧
          ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_linear_gradients hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq hrep hlin

/-- **`p.update`**: `e.upd.lin` (Section 11) off the mask and the holes; this is
`p_update_residual_linear_offHoles` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_linear_offHoles (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
            dat.f (nSub d) x +
              (chiLin p dat n σ Pm st ω x - 1) • st.residual ω (p.S.m n) x +
              (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_linear_offHoles hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq hrep hlin

/-- **`p.update`**: `e.upd.lin` (Section 11) on the selected holes; this is
`p_update_residual_linear_onHole` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_p_update_residual_linear_onHole (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
        ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
            (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => p_update_residual_linear_onHole hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq hrep hlin

/-- **`p.update`**: the invariant of the nonlinear step (Section 11); this is
`update_residual_invariant` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_update_residual_invariant (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      ∀ g, g ≤ n - 8 → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (dat.rhoSeq g) Dρ ∧
          ∀ k, LocallyIntegrable (fun x => Dρ x k) volume) ∧
        (∀ i j, HasWeakGradientOn univ (fun x => dat.hSeq g x i j) (Dh i j) ∧
          ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume) ∧
        (∀ D ∈ selectedHoles p n Pm st ω, IsPassingHole p n Pm st ω D →
          n - g < holeGen p st.labels D → ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x = 0) ∧
        (∀ D ∈ selectedHoles p n Pm st ω,
          ¬ (IsPassingHole p n Pm st ω D ∧ n - g < holeGen p st.labels D) →
          ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x =
              dat.rhoSeq g x • deltaB p n ω x) := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => update_residual_invariant hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq hrep hlin

/-- **`p.update`**: `e.upd.final` (Section 11); this is
`update_residual_final` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_update_residual_final (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
      ∀ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (dat.rhoSeq (n - 8)) Dρ' →
        (∀ k, LocallyIntegrable (fun x => Dρ' x k) volume) →
        (∀ i j, HasWeakGradientOn univ (fun x => dat.hSeq (n - 8) x i j) (Dh' i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh' i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq (n - 8)) Dρ' Dh' x =
            (∏ g ∈ Finset.range (n - 8), nlChi (nlPG p n Pm st ω g) (dat.nl g) x) •
                gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x +
              ∑ g ∈ Finset.range (n - 8),
                (∏ g' ∈ (Finset.range (n - 8)).filter (g < ·),
                    nlChi (nlPG p n Pm st ω g') (dat.nl g') x) •
                  ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).E x := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => update_residual_final hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω hLift hstand hΦ hH hdat hq hrep hlin

/-- **`p.update`**: the output residual vanishes on every passing hole (Section 11); this is
`update_b_of_data` with the clauses of `l.patch`(a) discharged. -/
theorem trialClose_update_b_of_data (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (upd : FieldPair d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      upd.IsRepresentative → upd.rho =ᵐ[volume] dat.rhoSeq (n - 8) →
      upd.h =ᵐ[volume] dat.hSeq (n - 8) →
      ∀ D : Hole d, IsPassingHole p n Pm st ω D → ∀ᵐ x ∂volume.restrict D.carrier,
        gaugedDrift ω.a (ω.b (p.S.m (n + 1))) upd.rho upd.drho upd.dh x = 0 := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_update_premises hd)
    (fun _ => update_b_of_data hd) ?_
  intro κ _ K E α S η Lam kit _ _ _ _ hpre horig dat n σ Pm st ω upd hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨hLift, hstand, hΦ, hq, hlin⟩ :=
    hpre dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact horig κ E η Lam kit dat n σ Pm st ω upd hLift hstand hΦ hH hdat hq hrep hlin

end IsotropicDrift.Construction

end
