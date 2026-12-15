/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.LpSpace
public import Mathlib.MeasureTheory.Function.Holder
import IsotropicDrift.Foundations.PatchCore.Iteration
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Multiplication by the drift in the Neumann iteration

The operator `F ↦ v d_F|_D` of Section 11 of an earlier version is the composition of
the restricted bounded response with Hölder multiplication.
-/

public section

open MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

variable {d : ℕ} {D : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Hölder multiplication operator for Section 11 of an earlier version. -/
@[expose] noncomputable def patchPerturbation
    (response : HilbertVectorLp D p →L[ℝ] ScalarLp D ⊤)
    (v : HilbertVectorLp D p) : HilbertVectorLp D p →L[ℝ] HilbertVectorLp D p :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)).holderL (volumeOn D) ⊤ p p).flip v ∘L
    response

/-- The operator of Section 11 of an earlier version multiplies the response by the drift. -/
theorem patchPerturbation_ae (response : HilbertVectorLp D p →L[ℝ] ScalarLp D ⊤)
    (v F : HilbertVectorLp D p) :
    ⇑(patchPerturbation response v F) =ᵐ[volumeOn D] fun x => (response F x) • v x :=
  ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.lsmul ℝ ℝ) (response F) v

/-- Hölder's inequality pays for the perturbation in Section 11 of an earlier version. -/
theorem norm_patchPerturbation_le (response : HilbertVectorLp D p →L[ℝ] ScalarLp D ⊤)
    (v : HilbertVectorLp D p) :
    ‖patchPerturbation response v‖ ≤ ‖response‖ * ‖v‖ := by
  have hsmul : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [one_mul] using ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (E := HilbertVec d) x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro F
  change ‖(ContinuousLinearMap.lsmul ℝ ℝ).holder p (response F) v‖ ≤ _
  calc
    _ ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)‖ * ‖response F‖ * ‖v‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * (‖response‖ * ‖F‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hsmul (response.le_opNorm F) (norm_nonneg _) zero_le_one) (norm_nonneg _)
    _ = _ := by ring

/-- The series in Section 11 of an earlier version has the equation `F = (1 + d_F) v`
and the factor `4/3` in the same component norm. -/
theorem patch_neumann_source (response : HilbertVectorLp D p →L[ℝ] ScalarLp D ⊤)
    (v : HilbertVectorLp D p) (hsmall : ‖response‖ * ‖v‖ ≤ 1 / 4) :
    let S := patchPerturbation response v
    let F := ∑' k : ℕ, (S ^ k) v
    (∀ᵐ x ∂volumeOn D, F x = (1 + response F x) • v x) ∧
      ‖F‖ ≤ (4 / 3 : ℝ) * ‖v‖ := by
  let S := patchPerturbation response v
  let F := ∑' k : ℕ, (S ^ k) v
  obtain ⟨hF, hbound, _⟩ :=
    neumann_series_fixed_point S ((norm_patchPerturbation_le response v).trans hsmall) v
  refine ⟨?_, hbound⟩
  filter_upwards [Lp.coeFn_add v (S F), patchPerturbation_ae response v F] with x hx hS
  have hxF := congrArg (fun G : HilbertVectorLp D p => G x) hF
  change F x = (v + S F) x at hxF
  rw [hxF, hx, Pi.add_apply]
  change v x + (S F) x = (1 + response F x) • v x
  rw [show (S F) x = _ from hS, add_smul, one_smul]

end IsotropicDrift.Foundations.PatchCore
