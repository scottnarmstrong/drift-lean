/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
import IsotropicDrift.Proofs.GraphNodes.l_drift_cube_compare

/-!
# Graph node `e.increments.m`

Section 6: with `λ = 1`, for `m ∈ ℕ₀` and `z ∈ ℤ^d` the cube `z + □_m` lies in
`z + □_{m+1}` and has `3^{-d}` times its volume, so (A3) at the index `m + 1` and
`3^{1/2-α} ≤ 1` give `‖b_{m+1} - b_m‖_{L̲^{2d}(z+□_m)} ≤ O_{Γ₁}(η 3^{-αm})`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ}

/-- **`e.increments.m`** (Section 6): the drift increment on the cube one scale below
its index.  Only `α ≥ 1/2` and `η ≥ 0` are used. -/
theorem graphNodeB_e_increments_m {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {η α : ℝ} (hd : 0 < d)
    (hη : 0 ≤ η) (hα : 1 / 2 ≤ α) (hscale : ScaleDecomposition P 1 η α a bs) (m : ℕ)
    (z : Fin d → ℤ) :
    IsBigOGammaOne P
      (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
        (fun x => vecEuclideanNorm (bs (m + 1) ω x - bs m ω x)))
      (η * (3 : ℝ) ^ (-(α * m))) := by
  intro t ht
  have hbig := (hscale (m + 1)).2 z t ht
  refine (measure_mono fun ω hω => ?_).trans hbig
  change ENNReal.ofReal (t * (η * (3 : ℝ) ^ (-(α * m)))) < _ at hω
  change ENNReal.ofReal (t * (η * 1 * (3 : ℝ) ^ (-(α * ((m + 1 : ℕ) : ℝ))))) <
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ (m + 1)))
      (fun x => vecEuclideanNorm (bs (m + 1) ω x - bs m ω x))
  by_contra h
  rw [not_lt] at h
  refine absurd hω (not_lt.mpr ?_)
  have hvol := GraphNodes.graphNode_l_drift_cube_volume hd z (Nat.le_succ m)
    (fun x => vecEuclideanNorm (bs (m + 1) ω x - bs m ω x))
  rw [show (((m.succ : ℕ) : ℝ) - m) / 2 = (1 / 2 : ℝ) by
    rw [Nat.cast_succ, add_sub_cancel_left]] at hvol
  refine hvol.trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(α * ((m + 1 : ℕ) : ℝ))) ≤
      (3 : ℝ) ^ (-(α * m)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith only [hα]
  have h0 : 0 ≤ t * η := mul_nonneg (zero_le_one.trans ht) hη
  calc (3 : ℝ) ^ (1 / 2 : ℝ) * (t * (η * 1 * (3 : ℝ) ^ (-(α * ((m + 1 : ℕ) : ℝ)))))
      = t * η * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(α * ((m + 1 : ℕ) : ℝ)))) := by ring
    _ ≤ t * η * (3 : ℝ) ^ (-(α * m)) := mul_le_mul_of_nonneg_left hpow h0
    _ = t * (η * (3 : ℝ) ^ (-(α * m))) := mul_assoc _ _ _

end IsotropicDrift.GraphNodesB

end
