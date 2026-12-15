/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Normalized norms of sums of four terms

Used for the Hölder estimates of Section 12, where the four gradient magnitudes of (S2) and
the four localized fills are combined into one factor each.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A constant multiple of a sum of four terms with normalized `L^t` norms at most `Λ`. -/
theorem avg_fourSum_le {t : ℝ≥0∞} (ht : 1 ≤ t) {Q : Set (Vec d)} {f₁ f₂ f₃ f₄ : Vec d → ℝ}
    {Λ c : ℝ} (hc : 0 ≤ c) (hΛ : 0 ≤ Λ)
    (h₁ : avgLpNorm t Q f₁ ≤ ENNReal.ofReal Λ) (h₂ : avgLpNorm t Q f₂ ≤ ENNReal.ofReal Λ)
    (h₃ : avgLpNorm t Q f₃ ≤ ENNReal.ofReal Λ) (h₄ : avgLpNorm t Q f₄ ≤ ENNReal.ofReal Λ) :
    avgLpNorm t Q (fun x => c * (f₁ x + f₂ x + f₃ x + f₄ x)) ≤
      ENNReal.ofReal (4 * c * Λ) := by
  unfold avgLpNorm at *
  have hsum : eLpNorm (fun x => f₁ x + f₂ x + f₃ x + f₄ x) t ((volume Q)⁻¹ • volume.restrict Q) ≤
      ENNReal.ofReal (4 * Λ) := by
    calc _ ≤ eLpNorm (fun x => f₁ x + f₂ x + f₃ x) t ((volume Q)⁻¹ • volume.restrict Q) +
          eLpNorm f₄ t ((volume Q)⁻¹ • volume.restrict Q) := eLpNorm_add_le ht
      _ ≤ (eLpNorm (fun x => f₁ x + f₂ x) t ((volume Q)⁻¹ • volume.restrict Q) +
          eLpNorm f₃ t ((volume Q)⁻¹ • volume.restrict Q)) + eLpNorm f₄ t _ :=
        add_le_add_left (eLpNorm_add_le ht) _
      _ ≤ ((eLpNorm f₁ t ((volume Q)⁻¹ • volume.restrict Q) +
          eLpNorm f₂ t ((volume Q)⁻¹ • volume.restrict Q)) +
          eLpNorm f₃ t _) + eLpNorm f₄ t _ :=
        add_le_add_left (add_le_add_left (eLpNorm_add_le ht) _) _
      _ ≤ ((ENNReal.ofReal Λ + ENNReal.ofReal Λ) + ENNReal.ofReal Λ) + ENNReal.ofReal Λ :=
        add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
      _ = ENNReal.ofReal (4 * Λ) := by
        rw [show (4 : ℝ) * Λ = Λ + Λ + Λ + Λ by ring, ENNReal.ofReal_add (by positivity) hΛ,
          ENNReal.ofReal_add (by positivity) hΛ, ENNReal.ofReal_add hΛ hΛ]
  have hmul : (fun x => c * (f₁ x + f₂ x + f₃ x + f₄ x)) =
      c • (fun x => f₁ x + f₂ x + f₃ x + f₄ x) := rfl
  rw [hmul, eLpNorm_const_smul, Real.enorm_of_nonneg hc]
  calc ENNReal.ofReal c * _ ≤ ENNReal.ofReal c * ENNReal.ofReal (4 * Λ) :=
        mul_le_mul_right hsum _
    _ = ENNReal.ofReal (4 * c * Λ) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring

end IsotropicDrift.Construction

end
