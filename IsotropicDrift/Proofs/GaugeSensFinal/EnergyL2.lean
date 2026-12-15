/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
public import IsotropicDrift.Construction.KitNotation

/-!
# `L²` norms of the potential gradients from the energy bound

The paper, Section 12: the energy bound
`∫_{D₀} |∇u|² + |∇v|² ≤ (M/λ_*) |Q| D_P` gives the `L²(D₀)` norms in the form used by the Sobolev
estimate.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem eLpNorm_two_le_sqrt_of_integral_sq_le {S : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) {E : ℝ}
    (h : ∫ x in S, (f x) ^ 2 ≤ E) : eLpNorm f 2 (volume.restrict S) ≤ ENNReal.ofReal (Real.sqrt E) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (∫ x in S, ‖f x‖ ^ (ENNReal.toReal 2)) = ∫ x in S, (f x) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  rw [h2, Real.sqrt_eq_rpow]
  have h0 : 0 ≤ ∫ x in S, (f x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have : (ENNReal.toReal 2)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [this]
  exact Real.rpow_le_rpow h0 h (by norm_num)

/-- The `L²(D)` norms of both potential gradients from the energy bound. -/
theorem eLpNorm_grad_le_of_energy {Q D : Set (Vec d)} (hDQ : D ⊆ Q) (u v : H1Function Q)
    {E : ℝ}
    (h : ∫ x in D, (vecNormSq (u.grad x) + vecNormSq (v.grad x)) ≤ E) :
    eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict D) ≤
        ENNReal.ofReal (Real.sqrt E) ∧
      eLpNorm (fun x => vecEuclideanNorm (v.grad x)) 2 (volume.restrict D) ≤
        ENNReal.ofReal (Real.sqrt E) := by
  have hrestrict : volume.restrict D ≤ volume.restrict Q := Measure.restrict_mono_set _ hDQ
  have hm (w : H1Function Q) : MemLp (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict D) :=
    w.gradMemL2.memLp_vecEuclideanNorm.mono_measure hrestrict
  have hsz (w : H1Function Q) : IntegrableOn (fun x => vecNormSq (w.grad x)) D := by
    simpa only [IntegrableOn, vecEuclideanNorm_sq] using (hm w).integrable_sq
  have hu0 : 0 ≤ ∫ x in D, vecNormSq (u.grad x) :=
    integral_nonneg fun x => vecNormSq_nonneg _
  have hv0 : 0 ≤ ∫ x in D, vecNormSq (v.grad x) :=
    integral_nonneg fun x => vecNormSq_nonneg _
  rw [integral_add (hsz u) (hsz v)] at h
  constructor
  · refine eLpNorm_two_le_sqrt_of_integral_sq_le (hm u) ?_
    simp only [vecEuclideanNorm_sq]
    linarith only [h, hv0]
  · refine eLpNorm_two_le_sqrt_of_integral_sq_le (hm v) ?_
    simp only [vecEuclideanNorm_sq]
    linarith only [h, hu0]

end IsotropicDrift.Construction

end
