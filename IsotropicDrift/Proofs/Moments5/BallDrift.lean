/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.NormAvg
public import IsotropicDrift.Proofs.Moments5.NormTools
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The drift term on a ball of the chain (Section 14)

"Since `‖Δ‖_{L̲^{2d}(B_{2s})} ≤ C (R/s)^{1/2} ‖Δ‖`": if `B_{2s}(z) ⊆ 4U` (the open cube of side `4R`),
then `s ‖Δ‖_{L̲^{2d}(B_{2s}(z))} ≤ (s R √d)^{1/2} ‖Δ‖_{L̲^{2d}(4U)}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`‖Δ‖_{L̲^{2d}(B_{2s})} ≤ C (R/s)^{1/2} ‖Δ‖_{L̲^{2d}(4U)}`**, in the form
`s ‖Δ‖_{L̲^{2d}(B_{2s}(z))} ≤ √(s R √d) ‖Δ‖_{L̲^{2d}(4U)}`. -/
theorem sparse_ball_drift_le (hd : 0 < d) {xU z : Vec d} {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hsub : IsotropicDrift.eBall z (2 * s) ⊆ IsotropicDrift.cube xU (4 * R)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (IsotropicDrift.cube xU (4 * R))))
    (hfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) f ≠ ∞) :
    s * (avgLpNorm (2 * d : ℕ) (IsotropicDrift.eBall z (2 * s)) f).toReal ≤
      Real.sqrt (s * R * Real.sqrt d) *
        (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) f).toReal := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h2s : (0 : ℝ) < 2 * s := by positivity
  have hp : 2 * d ≠ 0 := by omega
  have hvA : volume (IsotropicDrift.cube xU (4 * R)) = ENNReal.ofReal ((4 * R) ^ d) :=
    sparse_volume_cube xU (by positivity)
  have hlow := sparse_le_volume_eBall hd z h2s
  have hB0 : volume (IsotropicDrift.eBall z (2 * s)) ≠ 0 := by
    refine (lt_of_lt_of_le ?_ hlow).ne'
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hBtop := sparse_volume_eBall_ne_top z h2s
  have h := sparse_avg_mono_real hp hsub hB0 (by rw [hvA]; exact ENNReal.ofReal_ne_top) hf hfin
  refine (mul_le_mul_of_nonneg_left h hs.le).trans ?_
  set X := (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) f).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  -- the volume ratio
  have hq : (volume (IsotropicDrift.cube xU (4 * R))).toReal /
        (volume (IsotropicDrift.eBall z (2 * s))).toReal ≤ (R * Real.sqrt d / s) ^ d := by
    rw [hvA, ENNReal.toReal_ofReal (by positivity)]
    have hl : (2 * (2 * s) / Real.sqrt d) ^ d ≤ (volume (IsotropicDrift.eBall z (2 * s))).toReal := by
      have := ENNReal.toReal_mono hBtop hlow
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hlpos : 0 < (2 * (2 * s) / Real.sqrt d) ^ d := by positivity
    rw [div_le_iff₀ (hlpos.trans_le hl)]
    calc (4 * R) ^ d = (R * Real.sqrt d / s) ^ d * (2 * (2 * s) / Real.sqrt d) ^ d := by
          rw [← mul_pow]; congr 1; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hroot : ((volume (IsotropicDrift.cube xU (4 * R))).toReal /
        (volume (IsotropicDrift.eBall z (2 * s))).toReal) ^ (1 / ((2 * d : ℕ) : ℝ)) ≤
      Real.sqrt (R * Real.sqrt d / s) := by
    have hnn : 0 ≤ (volume (IsotropicDrift.cube xU (4 * R))).toReal /
        (volume (IsotropicDrift.eBall z (2 * s))).toReal := by positivity
    refine (Real.rpow_le_rpow hnn hq (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.sqrt_eq_rpow (R * Real.sqrt d / s)]
    congr 1
    push_cast
    field_simp
  calc s * (((volume (IsotropicDrift.cube xU (4 * R))).toReal /
        (volume (IsotropicDrift.eBall z (2 * s))).toReal) ^ (1 / ((2 * d : ℕ) : ℝ)) * X)
      ≤ s * (Real.sqrt (R * Real.sqrt d / s) * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot hX) hs.le
    _ = Real.sqrt (s * R * Real.sqrt d) * X := by
        rw [← mul_assoc]
        congr 1
        rw [show s * R * Real.sqrt d = s ^ 2 * (R * Real.sqrt d / s) by field_simp,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]

end IsotropicDrift.Construction

end
