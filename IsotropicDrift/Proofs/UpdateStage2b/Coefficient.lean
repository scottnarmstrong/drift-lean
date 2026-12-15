/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateCells.Caccioppoli

/-!
# The coefficient `A = a_n^Z` of the comparison (Section 11)

`a_n^Z` is bounded and coercive on every bounded open set, and `ξ·Aξ ≥ ½|ξ|²`, `|Aξ| ≤ 2|ξ|`
off the old obstacle when `a_n` is within `2 c_eff` of `Id` there.
-/

public section

open Set Filter MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

private theorem s2b_vecDot_transpose (M : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul M.transpose ξ) = vecDot ξ (matVecMul M ξ) := by
  change dotProduct ξ (M.transpose.mulVec ξ) = dotProduct ξ (M.mulVec ξ)
  rw [Matrix.mulVec_transpose, dotProduct_comm ξ (Matrix.vecMul ξ M), Matrix.dotProduct_mulVec]

/-- `a_n^Z` is bounded and uniformly coercive on every bounded open set. -/
theorem s2b_trial_coercive {p : ConstructionParams d} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam)
    (hσ : 0 < σ) (hPm : MeasurableSet Pm) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    {B : Set (Vec d)} (hBo : IsOpen B) (hB : Bornology.IsBounded B) :
    ∃ μ M : ℝ, 0 < μ ∧ IsBoundedCoercive (trialCoeff σ Pm st ω) B μ M := by
  obtain ⟨μ, M, hμ, hT⟩ := trialCoeff_isBoundedCoercive (σ := σ) (Pm := Pm) (st := st) (ω := ω)
    hω hΛ hσ hPm hrep.1 hrep.2.1 hρ hskew hBo hB
  refine ⟨μ, M, hμ, ⟨fun i j => ?_, hT.bound_nonneg, ?_, ?_⟩⟩
  · simpa only [Matrix.transpose_apply] using hT.meas j i
  · filter_upwards [hT.bound] with x hx ξ
    have h := Foundations.RoughGradient.vecEuclideanNorm_matVecMul_transpose_le
      (M := (trialCoeff σ Pm st ω x).transpose) hT.bound_nonneg hx ξ
    rwa [Matrix.transpose_transpose] at h
  · filter_upwards [hT.coercive] with x hx ξ
    rw [← s2b_vecDot_transpose]
    exact hx ξ

/-- Near the identity off a set containing the exceptional balls. -/
theorem s2b_trial_near {σ c : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    {U Z E : Set (Vec d)} (hUm : MeasurableSet U) (hEm : MeasurableSet E) (hEZ : E ⊆ Z)
    (hc : 2 * c ≤ 1 / 4) (hσ : |σ - 1| ≤ 2 * c)
    (h : ∀ᵐ x ∂volume.restrict (U \ E), OpNormLe (st.coeff ω x - 1) (2 * c)) :
    ∀ᵐ x ∂volume.restrict U, x ∉ Z →
      (∀ ξ, vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (trialCoeff σ Pm st ω x) ξ)) ∧
      ∀ ξ, vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω x) ξ) ≤
        2 * vecEuclideanNorm ξ := by
  rw [ae_restrict_iff' hUm]
  filter_upwards [(ae_restrict_iff' (hUm.diff hEm)).mp h] with x hx hxU hxZ
  have hclose : OpNormLe (trialCoeff σ Pm st ω x - 1) (2 * c) := by
    classical
    unfold trialCoeff
    by_cases hP : x ∈ Pm
    · rw [ite_eq_left hP]
      intro ξ
      have e : matVecMul (σ • (1 : Mat d) - 1) ξ = (σ - 1) • ξ := by
        change (σ • (1 : Mat d) - 1).mulVec ξ = _
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
      rw [e, vecEuclideanNorm_smul]
      exact mul_le_mul_of_nonneg_right hσ (vecEuclideanNorm_nonneg _)
    · rw [ite_eq_right hP]
      exact hx ⟨hxU, fun hE => hxZ (hEZ hE)⟩
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · have h1 := (UpdateCells.near_identity_bounds hc hclose ξ).1
    linarith only [h1, vecNormSq_nonneg ξ]
  · have h1 := (UpdateCells.near_identity_bounds hc hclose ξ).2
    linarith only [h1, vecEuclideanNorm_nonneg ξ]

end IsotropicDrift.UpdateStage2b

end
