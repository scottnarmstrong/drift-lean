/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra

/-!
# The capped trial current lies in `L^{2d}` of the trial ball

For the trial `φ*_z` of substep `ν` (Section 11): `q_z = ϑ_z (f_ν + a_n^{Z,t} ∇φ*_z)` with
`ϑ_z ∈ {0, 1}` is in `L^{2d}(B_{4S}(z))` once `f_ν` and `∇φ*_z` are, and `a_n^Z` is bounded and
measurable on the ball (Section 11, "`a_n^Z` is locally bounded").
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem capTheta_eq_zero_or_one (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) :
    capTheta p dat n σ Pm st ω ν z = 0 ∨ capTheta p dat n σ Pm st ω ν z = 1 := by
  unfold capTheta
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- If `f` and `v` are in `L^{2d}(U)` and `A` is measurable and bounded a.e. on `U`, then
`f + Aᵗ v` is in `L^{2d}(U)`. -/
theorem vecMemLp_add_matTVec {U : Set (PDE.Vec d)} {f v : PDE.Vec d → PDE.Vec d}
    {A : PDE.Vec d → PDE.Mat d} {M : ℝ}
    (hf : VecMemLp (2 * d : ℕ) U f) (hv : VecMemLp (2 * d : ℕ) U v)
    (hA : AEStronglyMeasurable A (volume.restrict U))
    (hM : ∀ᵐ x ∂volume.restrict U, OpNormLe (A x) M) :
    VecMemLp (2 * d : ℕ) U (fun x => f x + matTVec (A x) (v x)) := by
  intro i
  have hterm : ∀ j : Fin d, MemLp (fun x => A x j i * v x j) (2 * d : ℕ) (volume.restrict U) := by
    intro j
    have hm : AEStronglyMeasurable (fun x => A x j i) (volume.restrict U) :=
      (continuous_apply i).comp_aestronglyMeasurable
        ((continuous_apply j).comp_aestronglyMeasurable hA)
    have hb : MemLp (fun x => A x j i) ⊤ (volume.restrict U) := by
      refine memLp_top_of_bound hm M ?_
      filter_upwards [hM] with x hx
      rw [Real.norm_eq_abs]
      exact Foundations.abs_apply_le_of_norm_matVecMul_le hx j i
    exact hb.mul (r := (2 * d : ℕ)) (hv j)
  have hsum : MemLp (fun x => ∑ j : Fin d, A x j i * v x j) (2 * d : ℕ) (volume.restrict U) :=
    memLp_finsetSum _ fun j _ => hterm j
  convert (hf i).add hsum using 1
  funext x
  simp only [matTVec, PDE.matVecMul, Matrix.transpose_apply, Pi.add_apply]

/-- The capped trial current `q_z` is in `L^{2d}(U)`. -/
theorem trialQ_vecMemLp (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    {U : Set (PDE.Vec d)} {M : ℝ}
    (hf : VecMemLp (2 * d : ℕ) U (dat.f ν)) (hv : VecMemLp (2 * d : ℕ) U (dat.dphi ν z))
    (hA : AEStronglyMeasurable (trialCoeff σ Pm st ω) (volume.restrict U))
    (hM : ∀ᵐ x ∂volume.restrict U, OpNormLe (trialCoeff σ Pm st ω x) M) :
    VecMemLp (2 * d : ℕ) U (trialQ p dat n σ Pm st ω ν z) := by
  have h := vecMemLp_add_matTVec hf hv hA hM
  intro i
  rcases capTheta_eq_zero_or_one p dat n σ Pm st ω ν z with h0 | h1
  · simp only [trialQ, h0, zero_smul, Pi.zero_apply]
    exact MeasureTheory.MemLp.zero
  · simp only [trialQ, h1, one_smul]
    exact h i

end IsotropicDrift.Construction

end
