/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra

/-!
# Integrability of the coefficient pairing

For square integrable fields `A`, `C` and a measurable coefficient field `B` with a pointwise
operator bound, the pairing `A · B C` is integrable. Used for the splitting of the integral over
the unmarked part in Section 12.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem integrable_vecDot_matVecMul {S : Set (Vec d)} {A C : Vec d → Vec d} {B : Vec d → Mat d}
    (hA : VecMemLp 2 S A) (hC : VecMemLp 2 S C)
    (hBm : AEStronglyMeasurable B (volume.restrict S)) {Bm : ℝ}
    (hBb : ∀ᵐ x ∂volume.restrict S, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (B x) ξ) ≤ Bm * vecEuclideanNorm ξ) :
    Integrable (fun x => vecDot (A x) (matVecMul (B x) (C x))) (volume.restrict S) := by
  simp only [vecDot, matVecMul_apply, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hm : MemLp (fun x => B x i j) ∞ (volume.restrict S) := by
    refine memLp_top_of_bound ?_ Bm ?_
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hBm
    · filter_upwards [hBb] with x hx
      rw [Real.norm_eq_abs]
      exact Foundations.abs_apply_le_of_norm_matVecMul_le (hx) i j
  have h2 : MemLp (fun x => B x i j * C x j) 2 (volume.restrict S) := hm.mul (hC j)
  simpa only [← mul_assoc] using (hA i).integrable_mul h2 |>.congr (Eventually.of_forall fun x => by
    simp [mul_assoc])

end IsotropicDrift.Construction

end
