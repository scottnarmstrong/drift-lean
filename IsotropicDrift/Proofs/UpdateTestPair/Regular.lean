/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# `𝐪* ∈ L^{2d}(B_{4S}(z))` for the uncapped trial (Section 11)

The trial `φ*_z` has `∇φ* ∈ L^{2d}_loc(B_{6S}(z))` (`trial_solve_substep`, unique a.e.), and
`a_n^{Z,t}` is bounded on `B_{6S}(z)`, so `𝐪* = f_ν + a_n^{Z,t}∇φ* ∈ L^{2d}(B_{4S}(z))`. This
discharges the hypothesis `VecMemLp (2d) B_{4S} 𝐪*` of `testPair_vector_identity`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **Integrability of the uncapped trial current** (Section 11): for any solution `φ*` of the
trial equation on `B_{6S}(z)`, `S = s_{ν+1}`, `𝐪* ∈ L^{2d}(B_{4S}(z))`. The hypotheses are those of
`trial_solve_substep`. -/
theorem testQstar_memLp (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ (p : ConstructionParams d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d),
      4 * p.K.cEff ≤ c₂ →
      InRealizationSpace p.Lam ω → 1 ≤ p.Lam → p.Lam ≤ 1 + p.K.c0 →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      removedSet p n st.labels ⊆ holeUnion p st →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∀ (f : Vec d → Vec d), (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) →
      ∀ (ν : ℕ) (z : Fin d → ℤ) (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (testQstar σ Pm st ω f dφ) := by
  obtain ⟨c₂, h0, h1, H⟩ := trial_solve_substep hd
  refine ⟨c₂, h0, h1, ?_⟩
  intro p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hrem hG1 hG2 hG3 f hf ν z φ dφ hφ
  obtain ⟨⟨φ', dφ', hsol', hreg'⟩, huniq⟩ :=
    H p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hrem hG1 hG2 hG3 f hf ν z
  have hD := (huniq φ φ' dφ dφ' hφ hsol').2
  let S := substepScale p n (ν + 1)
  have hS : 0 < S := substepScale_pos p n (ν + 1)
  let B := eBall (latticePoint z) (6 * S)
  let B4 := eBall (latticePoint z) (4 * S)
  have hBo := testPair_isOpen_eBall (latticePoint z) (6 * S)
  have hBb := testPair_isBounded_eBall (latticePoint z) (6 * S)
  have hB4B : B4 ⊆ B := testPair_eBall_mono _ (by linarith only [hS])
  -- the compact set `K = closed ball of radius 4S` lies in `B`
  have hKc : IsCompact (euclideanClosedBall (latticePoint z) (4 * S)) :=
    isCompact_euclideanClosedBall _ (by positivity)
  have hKB : euclideanClosedBall (latticePoint z) (4 * S) ⊆ B := fun y hy =>
    (show vecEuclideanNorm (y - latticePoint z) < 6 * S from
      ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hy).trans_lt
        (by linarith only [hS]))
  have hB4K : B4 ⊆ euclideanClosedBall (latticePoint z) (4 * S) := fun y hy =>
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      (le_of_lt (show vecEuclideanNorm (y - latticePoint z) < 4 * S from hy))
  have hdφ' (j : Fin d) : MemLp (fun x => dφ' x j) (2 * d : ℕ) (volume.restrict B4) :=
    (hreg' _ hKc hKB j).mono_measure (Measure.restrict_mono hB4K le_rfl)
  have hdφB : dφ =ᵐ[volume.restrict B4] dφ' := ae_restrict_of_ae_restrict_of_subset hB4B hD
  have hdφ (j : Fin d) : MemLp (fun x => dφ x j) (2 * d : ℕ) (volume.restrict B4) :=
    (hdφ' j).ae_eq (hdφB.mono fun x hx => (congrFun hx j).symm)
  have hdφP : MemLp dφ (2 * d : ℕ) (volume.restrict B4) := memLp_pi_iff.mpr hdφ
  -- the transposed trial coefficient is bounded on `B`
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, hE1]
  obtain ⟨μ, M, hμ, hT⟩ := trialCoeff_isBoundedCoercive hω hΛ1 hσpos hPm hrep.1 hrep.2.1 hρ hskew
    hBo hBb
  have hbound : ∀ᵐ x ∂volume.restrict B4, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω x).transpose ξ) ≤
        M * vecEuclideanNorm ξ := ae_restrict_of_ae_restrict_of_subset hB4B hT.bound
  have hnorm : MemLp (fun x => ‖dφ x‖) (2 * d : ℕ) (volume.restrict B4) := hdφP.norm
  refine fun j => ?_
  have hfj : MemLp (fun x => f x j) (2 * d : ℕ) (volume.restrict B4) :=
    (hf _ hKc j).mono_measure (Measure.restrict_mono hB4K le_rfl)
  have hAj : MemLp (fun x => matTVec (trialCoeff σ Pm st ω x) (dφ x) j) (2 * d : ℕ)
      (volume.restrict B4) := by
    refine MemLp.mono' (hnorm.const_mul (M * Real.sqrt d)) ?_ ?_
    · have hm (k : Fin d) : AEStronglyMeasurable (fun x => (trialCoeff σ Pm st ω x).transpose j k)
          (volume.restrict B4) := by
        have := (trialCoeff_entry_aestronglyMeasurable (σ := σ) hω hPm hrep.1 hrep.2.1 k j).mono_measure
          (Measure.restrict_le_self (μ := volume) (s := B4))
        simpa [Matrix.transpose_apply] using this
      have : (fun x => matTVec (trialCoeff σ Pm st ω x) (dφ x) j) =
          fun x => ∑ k, (trialCoeff σ Pm st ω x).transpose j k * dφ x k := by
        funext x
        simp [matTVec, matVecMul_apply]
      rw [this]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hm k).mul (hdφ k).aestronglyMeasurable
    · filter_upwards [hbound] with x hx
      rw [Real.norm_eq_abs]
      calc |matTVec (trialCoeff σ Pm st ω x) (dφ x) j|
          ≤ ‖matVecMul (trialCoeff σ Pm st ω x).transpose (dφ x)‖ := by
            simpa [matTVec, Real.norm_eq_abs] using
              norm_le_pi_norm (matVecMul (trialCoeff σ Pm st ω x).transpose (dφ x)) j
        _ ≤ vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω x).transpose (dφ x)) :=
            norm_le_vecEuclideanNorm _
        _ ≤ M * vecEuclideanNorm (dφ x) := hx _
        _ ≤ M * (Real.sqrt d * ‖dφ x‖) :=
            mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
              hT.bound_nonneg
        _ = M * Real.sqrt d * ‖dφ x‖ := by ring
  exact hfj.add hAj

end IsotropicDrift.Construction

end
