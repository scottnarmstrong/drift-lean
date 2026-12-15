/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# The current of a trial in `L^{2d}_loc` (Section 11)

If `∇φ*_z, f_ν ∈ L^{2d}(K)` on a compact `K` inside the ball and the transposed trial coefficient
is bounded there, then the capped current `𝐪_z = ϑ_z (f_ν + a_n^{Z,t} ∇φ*_z)` and the capped
gradient `ϑ_z ∇φ*_z` lie in `L^{2d}(K)`; `ϑ_z` is a constant.
-/

public section

open MeasureTheory
open PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A bounded measurable matrix field times an `L^{p}` vector field is `L^{p}`. -/
theorem vecMemLp_matTVec {μ : Measure (Vec d)} {p : ℝ≥0∞} {A : Vec d → Mat d} {M : ℝ} (hM0 : 0 ≤ M)
    (hAm : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ)
    (hM : ∀ᵐ x ∂μ, ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (A x) ξ) ≤ M * vecEuclideanNorm ξ)
    {v : Vec d → Vec d} (hv : ∀ i, MemLp (fun x => v x i) p μ) (i : Fin d) :
    MemLp (fun x => matVecMul (A x) (v x) i) p μ := by
  have hmeas : AEStronglyMeasurable (fun x => matVecMul (A x) (v x) i) μ := by
    simp only [matVecMul_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hAm i j).mul (hv j).aestronglyMeasurable
  have hg : MemLp (fun x => M * ∑ j, |v x j|) p μ :=
    (memLp_finsetSum _ fun j _ => (hv j).abs).const_mul M
  refine hg.mono' hmeas ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_apply_le_vecEuclideanNorm _ i).trans ((hx (v x)).trans ?_)
  exact mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sum_abs _) hM0

/-- The capped current `𝐪_z` and the capped gradient `ϑ_z ∇φ*_z` are in `L^{2d}(K)` (Section 11). -/
theorem vecMemLp_trialQ (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    {K : Set (Vec d)} {M : ℝ} (hM0 : 0 ≤ M)
    (hAm : ∀ i j, AEStronglyMeasurable (fun x => (trialCoeff σ Pm st ω x).transpose i j)
      (volume.restrict K))
    (hM : ∀ᵐ x ∂volume.restrict K, ∀ ξ : Vec d,
      vecEuclideanNorm (matTVec (trialCoeff σ Pm st ω x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hf : VecMemLp (2 * d : ℕ) K (dat.f ν)) (hdφ : VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) :
    VecMemLp (2 * d : ℕ) K (trialQ p dat n σ Pm st ω ν z) ∧
      VecMemLp (2 * d : ℕ) K (trialDPhi p dat n σ Pm st ω ν z) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := ((hf i).add (vecMemLp_matTVec (μ := volume.restrict K) hM0 hAm hM hdφ i)).const_mul
      (capTheta p dat n σ Pm st ω ν z)
    exact h
  · exact (hdφ i).const_mul (capTheta p dat n σ Pm st ω ν z)

end IsotropicDrift.Construction

end
