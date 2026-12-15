/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.UpdatePartition.CurrentK3
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.TrialFields
import IsotropicDrift.Proofs.UpdateTrialClose.Representative

/-!
# The currents of a substep, from the data of `d.update` alone

Section 11. Two premises of the current bounds follow from
`IsUpdateData`:

* `trialClose_trialQ_vecMemLp`: the trial currents `𝐪_z` are in `L^{2d}(B_{4S}(z))`
  (the mask being measurable);
* `trialClose_current_skew_gradient_bounds`: the bounds of `update_current_skew_gradient_bounds`
  for `𝐉_ν`, `𝕛_ν` and `𝐠_ν`, without the premise that the stored trial values `φ*_z` are
  continuous: the trials are replaced by their continuous representatives, which changes `𝐠_ν`
  on a null set only and changes neither `𝐉_ν` nor `𝕛_ν`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **The trial currents are in `L^{2d}(B_{4S}(z))`** (Section 11), for the data of a run of
`d.update` with a measurable mask. -/
theorem trialClose_trialQ_vecMemLp {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam) (hσ : 0 < σ)
    (hPm : MeasurableSet Pm) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) :
    ∀ ν < nSub d, ∀ z : Fin d → ℤ,
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
        (trialQ p dat n σ Pm st ω ν z) := by
  intro ν hν z
  set S := substepScale p n (ν + 1) with hSdef
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  set W := eBall (latticePoint z) (4 * S) with hW
  have h4 : 0 < 4 * S := by positivity
  have hWo : IsOpen W := HarnackCore.isOpen_eBall _ h4
  have hKc : IsCompact (closure W) := HarnackCore.eBall_closure_compact _ h4
  have hKB : closure W ⊆ eBall (latticePoint z) (6 * S) := by
    have hcl : closure W ⊆ {x | vecEuclideanNorm (x - latticePoint z) ≤ 4 * S} :=
      closure_minimal (fun x (hx : vecEuclideanNorm (x - latticePoint z) < 4 * S) =>
          Set.mem_ofPred.mpr hx.le)
        (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const)
    intro x hx
    exact lt_of_le_of_lt (hcl hx) (show 4 * S < 6 * S by linarith only [hS])
  have hWb : Bornology.IsBounded W := hKc.isBounded.subset subset_closure
  obtain ⟨μ, M, -, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ hσ hPm hrep.1 hrep.2.1
    hρ hskew hWo hWb
  have hf : VecMemLp (2 * d : ℕ) W (dat.f ν) := fun i =>
    (hdat.2.1 ν hν.le _ hKc i).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have hdφ : VecMemLp (2 * d : ℕ) W (dat.dphi ν z) := fun i =>
    (((hdat.2.2.2.2.1 ν hν).1 z).2 _ hKc hKB i).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  exact (vecMemLp_trialQ p dat n σ Pm st ω ν z hA.bound_nonneg hA.meas hA.bound hf hdφ).1

/-- Continuous representatives of all the trials of a run, simultaneously. -/
private theorem trialClose_continuous_trials (hd : 2 ≤ d) {p : ConstructionParams d}
    {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∃ φ : (Fin d → ℤ) → Vec d → ℝ, ∀ z : Fin d → ℤ, φ z =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn (φ z) (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  have h : ∀ z : Fin d → ℤ, ∃ v : Vec d → ℝ, v =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn v (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
    intro z
    have h6 : 0 < 6 * substepScale p n (ν + 1) := by
      unfold substepScale ScaleParameters.r
      positivity
    exact trialClose_exists_continuousOn_of_dirichlet hd (HarnackCore.isOpen_eBall _ h6)
      ((hdat.2.2.2.2.1 ν hν).1 z).1 ((hdat.2.2.2.2.1 ν hν).1 z).2
  choose φ hφ using h
  exact ⟨φ, hφ⟩

/-- **The current bounds of a substep** (Section 11), as
`update_current_skew_gradient_bounds` but without the continuity of the stored trial values. -/
theorem trialClose_current_skew_gradient_bounds (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      let J := jNu p kit dat n σ Pm st ω ν
      let b := C E.cCap * (1 + (n : ℝ)) * M
      kit.mollifier = κ.mollifier →
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ᵐ x ∂volume, x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z)) →
      (∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal b) ∧
      (∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ b) ∧
      (∀ᵐ x ∂volume, S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ b) := by
  obtain ⟨C, hC, h⟩ := update_current_skew_gradient_bounds hd κ
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono h
  intro K α T h E η Λ kit dat n σ Pm st ω ν p S M J b hMoll hLift hStanding hH hΛ₁ hΛ hω hσ hρ
    hh hdat hq
  obtain ⟨φ, hφ⟩ := trialClose_continuous_trials (by omega) hdat ν.isLt
  -- the data with the continuous representatives of the trials of substep `ν`
  let dat' : UpdateData d := { dat with phi := Function.update dat.phi ν.val φ }
  have hphi : dat'.phi ν.val = φ := Function.update_self ..
  have hae : ∀ (μ : ℕ) (z : Fin d → ℤ), dat'.phi μ z =ᵐ[volume] dat.phi μ z := by
    intro μ z
    by_cases hμ : μ = ν.val
    · subst hμ
      rw [hphi]
      exact (hφ z).1
    · exact Filter.EventuallyEq.of_eq (congrFun (Function.update_of_ne hμ _ _) z)
  have hcap : ∀ (μ : ℕ) (z : Fin d → ℤ),
      capTheta p dat' n σ Pm st ω μ z = capTheta p dat n σ Pm st ω μ z := by
    intro μ z
    have he : eLpNorm (dat'.phi μ z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (μ + 1)))) =
        eLpNorm (dat.phi μ z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (μ + 1)))) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (hae μ z))
    unfold capTheta
    rw [he]
  have hQ : ∀ z : Fin d → ℤ,
      trialQ p dat' n σ Pm st ω ν z = trialQ p dat n σ Pm st ω ν z := by
    intro z
    funext x
    unfold trialQ
    rw [hcap]
  have hJ : jNu p kit dat' n σ Pm st ω ν = jNu p kit dat n σ Pm st ω ν := by
    funext x
    unfold jNu jQ liftZI
    simp only [hQ]
    rfl
  have hjj : jjNu p kit dat' n σ Pm st ω ν = jjNu p kit dat n σ Pm st ω ν := by
    funext x
    unfold jjNu
    rw [hJ]
  have hg : gNu p kit dat' n σ Pm st ω ν =ᵐ[volume] gNu p kit dat n σ Pm st ω ν := by
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
        dat'.phi ν z x = dat.phi ν z x := ae_all_iff.mpr fun z => hae ν z
    filter_upwards [hall] with x hx
    have ht : ∀ z : Fin d → ℤ, trialPhi p dat' n σ Pm st ω ν z x =
        trialPhi p dat n σ Pm st ω ν z x := by
      intro z
      unfold trialPhi
      rw [hcap, hx]
    unfold gNu
    simp only [ht, hJ]
    rfl
  have hres := h E η Λ kit dat' n σ Pm st ω ν hMoll hLift hStanding hH hΛ₁ hΛ hω hσ hρ hh
    hdat.2.2.1 (fun z => hdat.2.2.2.1 ν.val ν.isLt z) (fun z => by
      have hsol := ((hdat.2.2.2.2.1 ν.val ν.isLt).1 z).1
      refine ⟨?_, ?_, ?_⟩
      · rw [hphi]
        exact (hφ z).2
      · rw [hQ]
        exact hq z
      · exact trialClose_isDirichletSolution_congr_value hsol
          (ae_restrict_of_ae (hae ν z)))
    (by
      rw [hJ]
      exact (hdat.2.2.2.2.1 ν.val ν.isLt).2.1)
  obtain ⟨h1, h2, h3⟩ := hres
  rw [hJ] at h1
  rw [hjj] at h2
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3, hg] with x hx hx'
  rw [hx'] at hx
  exact hx

end IsotropicDrift.Construction

end
