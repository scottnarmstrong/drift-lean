/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.Currents
public import IsotropicDrift.Foundations.Deficit.ChildLaw
import IsotropicDrift.Foundations.Scaling.Affine
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # Current duality on the reference child

The paper, Section 10.
The current premise is made on the centered cube. Its weighted mean estimate
is transported to the actual child, with no change to the energy factor.
-/

public section

open MeasureTheory Matrix PDE Set
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms Scaling

/-- Translate the current estimate from the reference child to its actual
position in the parent cube. -/
theorem vecEuclideanNorm_weighted_mean_sub_le_of_centered_current
    {d : ℕ} {R ξ : ℝ} (hR : 0 < R) (hξ : 0 ≤ ξ) (z : Vec d)
    (c : Vec d → Mat d) (hc : IsCGData (cube z R) c)
    (v : H1Function (cube z R))
    (hcurrent : ∀ a : Vec d, ∃ J : Vec d → Vec d,
      IsSolenoidalZero (cube 0 R) (fun x => J x - a) ∧
      (⨍ x in cube 0 R, vecEuclideanNorm (ellipticNormalizer (c (z + x)) *ᵥ J x - a) ^ 2) ≤
        ξ * vecEuclideanNorm a ^ 2) :
    let Y := fun x => CFC.sqrt (symmPart (c x)) *ᵥ v.grad x
    vecEuclideanNorm (vectorIntegralAverage (cube z R) Y -
      vectorIntegralAverage (cube z R) v.grad) ≤
        Real.sqrt ξ * Real.sqrt (integralAverage (cube z R) (fun x => vecEuclideanNorm (Y x) ^ 2)) := by
  intro Y
  have hdom : affineDomain (-z) 1 (cube z R) = cube (0 : Vec d) R := by
    ext x
    rw [mem_affineDomain_iff one_ne_zero, inv_one, one_smul, sub_neg_eq_add]
    constructor <;> intro h i hi <;> specialize h i hi <;>
      simp only [Pi.add_apply, Pi.zero_apply] at h ⊢ <;>
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  let v₀ := castH1 hdom (affineH1 v (-z) one_pos)
  have hgrad (x : Vec d) : v₀.grad x = v.grad (z + x) := by
    simp only [v₀, castH1_grad, affineH1_grad, inv_one, one_smul, sub_neg_eq_add, add_comm]
  let Y₀ := fun x => CFC.sqrt (symmPart (c (z + x))) *ᵥ v₀.grad x
  have hY₀ (x : Vec d) : Y₀ x = Y (z + x) := by simp only [Y₀, hgrad, Y]
  obtain ⟨_, _, μ, M, hEll⟩ := isCGData_iff_exists_ellipticOn.mp (isCGData_centered_child z hR hc)
  have h := vecEuclideanNorm_weighted_mean_sub_le hEll (volume_cube_lt_top 0 hR) hξ v₀ hcurrent
  have havg (f : Vec d → ℝ) :
      integralAverage (cube 0 R) (fun x => f (z + x)) = integralAverage (cube z R) f := by
    have hv := integralAverage_comp_affineInv (-z) one_pos (cube z R) f
    rw [hdom] at hv
    simpa only [inv_one, one_smul, sub_neg_eq_add, add_comm] using hv
  have hvec (F : Vec d → Vec d) :
      vectorIntegralAverage (cube 0 R) (fun x => F (z + x)) = vectorIntegralAverage (cube z R) F := by
    ext i
    simp only [vectorIntegralAverage_apply]
    exact havg (fun x => F x i)
  change vecEuclideanNorm (vectorIntegralAverage (cube 0 R) Y₀ -
    vectorIntegralAverage (cube 0 R) v₀.grad) ≤
    Real.sqrt ξ * Real.sqrt (⨍ x in cube 0 R, vecEuclideanNorm (Y₀ x) ^ 2) at h
  simp only [funext hgrad, funext hY₀, hvec, setAverage_eq, Measure.real, smul_eq_mul] at h
  change _ ≤ Real.sqrt ξ * Real.sqrt (integralAverage (cube 0 R)
    (fun x => vecEuclideanNorm (Y (z + x)) ^ 2)) at h
  rw [havg (fun x => vecEuclideanNorm (Y x) ^ 2)] at h
  exact h

end IsotropicDrift.Foundations.ContractionClaim

end
