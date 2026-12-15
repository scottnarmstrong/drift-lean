/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Pointwise
import IsotropicDrift.Foundations.Extension.PowerMaximal

/-!
# The local gradient norm and the centered maximal function

The second comparison in Section 8 uses the volume of the concentric
observation ball of radius `3 C₀ t`, with (C_0) fixed by (d).
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE PDE.Trudinger Set MeasureTheory
open scoped ENNReal

/-- The middle term of Section 8 is bounded by the centered maximal function
of the masked (3/2)-power. The observation set can be the full exterior
or a locally padded exterior patch, as at Section 8. -/
theorem observation_norm_le_centered {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (x : Vec d) {t : ℝ}, 0 < t →
      ∀ {S V : Set (Vec d)} (f : Vec d → ℝ), MeasurableSet S →
      S ⊆ euclideanBall x (3 * cZero d * t) → S ⊆ V →
      AEStronglyMeasurable f (volumeOn S) →
      (ENNReal.ofReal t ^ (2 * (d : ℝ) / 3))⁻¹ *
        eLpNorm f (ENNReal.ofReal (3 / 2)) (volumeOn S) ≤
          C * centeredBallMaximal (fun y => |V.indicator f y| ^ (3 / 2 : ℝ)) x ^ (2 / 3 : ℝ) := by
  let A := 3 * cZero d
  have hA : 0 < A := by dsimp [A]; linarith only [four_thirds_le_cZero hd]
  let U := volume (euclideanBall (0 : Vec d) A)
  let W := U ^ (2 / 3 : ℝ)
  let D := ((2 : ℝ≥0∞) ^ d) ^ (2 / 3 : ℝ)
  have hW : W < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (volume_euclideanBall_ne_top _ hA.le)
  have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.pow_lt_top (by norm_num)).ne
  refine ⟨W * D, ENNReal.mul_lt_top hW hD, ?_⟩
  intro x t ht S V f hS hsub hV hf
  let B := euclideanBall x (A * t)
  let τ := ENNReal.ofReal t
  let Z := τ ^ (2 * (d : ℝ) / 3)
  let M := fun y => |V.indicator f y| ^ (3 / 2 : ℝ)
  have hB : 0 < A * t := mul_pos hA ht
  have hx : x ∈ B := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hB, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hB
  have hvol : volume B = U * τ ^ d := by
    dsimp only [B, U, τ]
    rw [volume_euclideanBall_eq_unit_mul_of_pos x hB,
      volume_euclideanBall_eq_unit_mul_of_pos (0 : Vec d) hA, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg hA.le _), ENNReal.ofReal_pow ht.le]
    ac_rfl
  have hpow : volume B ^ (2 / 3 : ℝ) = W * Z := by
    rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (d : ℝ) * (2 / 3 : ℝ) = 2 * (d : ℝ) / 3 by ring]
  have hZ : Z⁻¹ * Z = 1 :=
    ENNReal.inv_mul_cancel
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top)
  have hloc := eLpNorm_restrict_le_powerBallMaximal hB (by norm_num : 0 < (3 / 2 : ℝ))
    hx hS hsub hV hf
  rw [show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num, hpow] at hloc
  have hmax : powerBallMaximal (3 / 2) (V.indicator f) x ≤ D * centeredBallMaximal M x ^ (2 / 3 : ℝ) := by
    rw [powerBallMaximal, show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num]
    exact (ENNReal.rpow_le_rpow (uncenteredBallMaximal_le_centered M x) (by norm_num)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
  change Z⁻¹ * _ ≤ W * D * _
  calc
    _ ≤ Z⁻¹ * ((W * Z) * (D * centeredBallMaximal M x ^ (2 / 3 : ℝ))) :=
      mul_le_mul_right (hloc.trans (mul_le_mul_right hmax _)) _
    _ = W * D * centeredBallMaximal M x ^ (2 / 3 : ℝ) * (Z⁻¹ * Z) := by ac_rfl
    _ = _ := by rw [hZ, mul_one]

end IsotropicDrift.Foundations.ExtensionCore

end
