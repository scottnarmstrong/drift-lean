/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# The gauged coefficient is bounded and coercive on a bounded open set

For a state whose pair `(ρ, h)` is a continuous representative with `ρ > 0` and `h` skew, the
coefficient `a_n = ρ_n a - h_n` is "bounded and qualitatively coercive on `2W`"
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Foundations.RoughDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

private theorem vecDot_matVecMul_transpose' (M : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul M.transpose ξ) = vecDot ξ (matVecMul M ξ) := by
  change dotProduct ξ (M.transpose.mulVec ξ) = dotProduct ξ (M.mulVec ξ)
  rw [Matrix.mulVec_transpose, dotProduct_comm ξ (Matrix.vecMul ξ M), Matrix.dotProduct_mulVec]

/-- The coefficient `a_n` is measurable, bounded and uniformly coercive on every bounded open
set (Section 11). -/
theorem coeff_isBoundedCoercive {p : ConstructionParams d} {st : State d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    {U : Set (Vec d)} (hUo : IsOpen U) (hU : Bornology.IsBounded U) :
    AEStronglyMeasurable (st.coeff ω) (volume.restrict U) ∧
      ∃ μ M : ℝ, 0 < μ ∧ IsBoundedCoercive (st.coeff ω) U μ M := by
  obtain ⟨μ, M, hμ, hT⟩ := trialCoeff_isBoundedCoercive (σ := 1) (Pm := (∅ : Set (Vec d)))
    hω hΛ one_pos MeasurableSet.empty hrep.1 hrep.2.1 hρ hskew hUo hU
  have he : (fun x => (trialCoeff 1 ∅ st ω x).transpose) = fun x => (st.coeff ω x).transpose := by
    funext x
    simp only [trialCoeff, Set.mem_empty_iff_false, ↓reduceIte]
  rw [he] at hT
  have hmeas : ∀ i j, AEStronglyMeasurable (fun x => st.coeff ω x i j) (volumeOn U) :=
    fun i j => by
      simpa only [Matrix.transpose_apply] using hT.meas j i
  have hae : AEStronglyMeasurable (st.coeff ω) (volume.restrict U) := by
    have h : AEMeasurable (fun x => (fun i j => st.coeff ω x i j : Fin d → Fin d → ℝ))
        (volume.restrict U) :=
      AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => (hmeas i j).aemeasurable
    exact h.aestronglyMeasurable
  refine ⟨hae, μ, M, hμ, ⟨hmeas, hT.bound_nonneg, ?_, ?_⟩⟩
  · filter_upwards [hT.bound] with x hx ξ
    have h := Foundations.RoughGradient.vecEuclideanNorm_matVecMul_transpose_le
      (M := (st.coeff ω x).transpose) hT.bound_nonneg hx ξ
    rwa [Matrix.transpose_transpose] at h
  · filter_upwards [hT.coercive] with x hx ξ
    rw [← vecDot_matVecMul_transpose']
    exact hx ξ

end IsotropicDrift.UpdateCells

end
