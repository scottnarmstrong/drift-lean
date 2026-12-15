/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.EnergyBound
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# `p.update`, Step 2: the trial energy bound `e.upd.trialenergy` (Section 11)

For every trial (capped or not), testing its equation with `φ*_z` gives, as `σ_{a_n^Z} ≥ ½ Id`
off `𝒰_n`, where `f_ν` is carried,
`‖1_{ℝ^d ∖ 𝒰_n} ∇φ*_z‖_{L²} ≤ 2 ‖f_ν‖_{L²(B_{6S}(z))}`.
The trial `φ*_z` is defined on `B_{6S}(z)` only, so the left norm is over `B_{6S}(z) ∖ 𝒰_n`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem vecDot_transpose' (M : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul M.transpose ξ) = vecDot ξ (matVecMul M ξ) := by
  change ξ ⬝ᵥ M.transpose.mulVec ξ = ξ ⬝ᵥ M.mulVec ξ
  rw [Matrix.mulVec_transpose, dotProduct_comm ξ (ξ ᵥ* M), Matrix.dotProduct_mulVec]

private theorem matVecMul_smul_one' (σ : ℝ) (ξ : Vec d) :
    matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := by
  change (σ • (1 : Mat d)).mulVec ξ = σ • ξ
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The residuals `f_ν`, `ν ≤ n_sub`, carry no mass on the holes (Section 11). -/
theorem f_ae_zero_on_holeUnion {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d}
    {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂volume, x ∈ holeUnion p st → dat.f ν x = 0 := by
  have key : ∀ g : Vec d → Vec d, dat.f ν =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ g →
      ∀ᵐ x ∂volume, x ∈ holeUnion p st → dat.f ν x = 0 := by
    intro g hg
    filter_upwards [hg] with x hx hxh
    rw [hx]
    simp [vecIndicator, hxh]
  cases ν with
  | zero => exact key _ hdat.1
  | succ k => exact key _ (hdat.2.2.2.2.1 k (by omega)).2.2.2.2

/-- **`p.update`, Step 2** (Section 11, `e.upd.trialenergy`): for every trial, capped or not,
`‖1_{ℝ^d ∖ 𝒰_n} ∇φ*_z‖_{L²} ≤ 2 ‖f_ν‖_{L²(B_{6S}(z))}` (the trial is defined on `B_{6S}(z)`). -/
theorem trial_energy (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d)
      (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
      (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels → InRealizationSpace Λ ω → |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d →
      vecLpNorm 2 (eBall (latticePoint z) (6 * substepScale p n (ν + 1)) \
          removedSet p n st.labels) (dat.dphi ν z) ≤
        2 * vecLpNorm 2 (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) (dat.f ν) := by
  apply ForHierarchyScales.mono (removed_subset_holes hd)
  intro K α T hrem E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hH hω hσ hρ hskew hH3 hdat hν
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r
    positivity
  set S := substepScale p n (ν + 1)
  set B := eBall (latticePoint z) (6 * S) with hBdef
  have hBo : IsOpen B := Foundations.ConstitutiveCore.isOpen_eBall _ _
  have hUo : IsOpen (removedSet p n st.labels) := isOpen_ballsUnion _
  have hUholes : removedSet p n st.labels ⊆ holeUnion p st :=
    (hrem n st.labels hH).1.trans (hrem n st.labels hH).2
  have hsol := ((hdat.2.2.2.2.1 ν hν).1 z).1
  have hF2 : VecMemLp 2 B (dat.f ν) := by
    have : IsFiniteMeasure (volume.restrict B) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr
        (Foundations.HarnackCore.volume_eBall_ne_top _ (by linarith only [hS]))
    have hc := Foundations.HarnackCore.eBall_closure_compact (d := d) (latticePoint z)
      (r := 6 * S) (by linarith only [hS])
    intro i
    exact ((hdat.2.1 ν hν.le _ hc i).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).mono_exponent
        (by exact_mod_cast (by omega : 2 ≤ 2 * d))
  have hcE := K.cEff_pos
  have hcE1 := K.cEff_le
  have hσlow : 7 / 8 ≤ σ := by linarith only [(abs_le.mp hσ).1, hcE1]
  have hcoerAE : ∀ᵐ x ∂(volume : Measure (Vec d)),
      (∀ ξ, 0 ≤ vecDot ξ (matVecMul (trialCoeff σ Pm st ω x).transpose ξ)) ∧
      (x ∉ removedSet p n st.labels → ∀ ξ,
        vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (trialCoeff σ Pm st ω x).transpose ξ)) := by
    filter_upwards [hω.2.1, hH3] with x hax hh3
    have hq : ∀ ξ, vecDot ξ (matVecMul (trialCoeff σ Pm st ω x).transpose ξ) =
        vecDot ξ (matVecMul (trialCoeff σ Pm st ω x) ξ) := fun ξ => vecDot_transpose' _ ξ
    by_cases hm : x ∈ Pm
    · have hσq : ∀ ξ, vecDot ξ (matVecMul (trialCoeff σ Pm st ω x) ξ) = σ * vecNormSq ξ := by
        intro ξ
        rw [trialCoeff, ite_eq_left hm, matVecMul_smul_one']
        change ξ ⬝ᵥ σ • ξ = _
        rw [dotProduct_smul, smul_eq_mul]
        rfl
      refine ⟨fun ξ => ?_, fun _ ξ => ?_⟩
      · rw [hq, hσq]
        exact mul_nonneg (by linarith only [hσlow]) (vecNormSq_nonneg ξ)
      · rw [hq, hσq]
        nlinarith only [hσlow, vecNormSq_nonneg ξ]
    · have hge : ∀ ξ, st.fields.rho x * vecNormSq ξ ≤
          vecDot ξ (matVecMul (trialCoeff σ Pm st ω x) ξ) := by
        intro ξ
        rw [trialCoeff, ite_eq_right hm]
        exact gauged_coercive (hρ x) (hax ξ).1 (hskew x)
      refine ⟨fun ξ => ?_, fun hxU ξ => ?_⟩
      · rw [hq]
        exact (mul_nonneg (hρ x).le (vecNormSq_nonneg ξ)).trans (hge ξ)
      · rw [hq]
        have h0 := hh3 hxU (basisVec (⟨0, by omega⟩ : Fin d))
        rw [vecEuclideanNorm_basisVec, mul_one] at h0
        have h1 := (vecEuclideanNorm_nonneg (matVecMul (st.fields.h x) _)).trans h0
        have h2 : (0 : ℝ) ≤ 2 ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
        have h3 := le_abs_self (st.fields.rho x - 1)
        have h4 := neg_abs_le (st.fields.rho x - 1)
        have h5 : 0 ≤ K.cEff * 2 ^ (-((n : ℝ) + 1)) := mul_nonneg hcE.le h2
        have hρhalf : 1 / 2 ≤ st.fields.rho x := by linarith only [h1, h5, h4, hcE1]
        refine le_trans ?_ (hge ξ)
        nlinarith only [hρhalf, vecNormSq_nonneg ξ]
  have hnn : ∀ᵐ x ∂volume.restrict B, ∀ ξ,
      0 ≤ vecDot ξ (matVecMul ((fun x => (trialCoeff σ Pm st ω x).transpose) x) ξ) :=
    ae_restrict_of_ae (hcoerAE.mono fun x hx => hx.1)
  have hhalf : ∀ᵐ x ∂volume.restrict B, x ∉ removedSet p n st.labels → ∀ ξ,
      vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul ((fun x => (trialCoeff σ Pm st ω x).transpose) x) ξ) :=
    ae_restrict_of_ae (hcoerAE.mono fun x hx => hx.2)
  have hzero : ∀ᵐ x ∂volume.restrict B, x ∈ removedSet p n st.labels → dat.f ν x = 0 :=
    ae_restrict_of_ae ((f_ae_zero_on_holeUnion hdat hν).mono fun x hx hxU => hx (hUholes hxU))
  have hsq := dirichlet_energy_sq_le hBo hUo.measurableSet hsol hF2 hnn hhalf hzero
  have hsub : B \ removedSet p n st.labels ⊆ B := Set.sdiff_subset
  have hDu : VecMemLp 2 (B \ removedSet p n st.labels) (dat.dphi ν z) := fun i =>
    (hsol.2.2.2.2.1 i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf' : VecMemLp 2 (B \ removedSet p n st.labels) (dat.f ν) := fun i =>
    (hF2 i).mono_measure (Measure.restrict_mono hsub le_rfl)
  refine (vecLpNorm_two_le_of_sq hDu hf' hsq).trans ?_
  gcongr
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)

end IsotropicDrift.Construction

end
