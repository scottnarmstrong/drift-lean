/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularL2Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for an annular step

For the uncut and anchored square-integrable steps the inverse radius
from the cutoff derivative cancels the radius in the potential bound.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem relative_volume_rpow {A Z : Set (Vec d)} {Q : ℝ} (hQ : 0 ≤ Q)
    (hZ₀ : 0 < volume Z) (hZt : volume Z ≠ ⊤)
    (hvol : volume A ≤ ENNReal.ofReal Q * volume Z) :
    (volume A) ^ (1 / (2 : ℝ)) * (volume Z) ^ (-(1 / (2 : ℝ))) ≤ ENNReal.ofReal (Real.sqrt Q) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := mul_le_mul_left (ENNReal.rpow_le_rpow hvol hhalf) ((volume Z) ^ (-(1 / (2 : ℝ))))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, mul_assoc, ← ENNReal.rpow_add _ _ hZ₀.ne' hZt,
    add_neg_cancel, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_rpow_of_nonneg hQ hhalf,
    ← Real.sqrt_eq_rpow] at h
  exact h

/-- One field step has a dimension- and template-dependent bound in
(L²), including the exterior-anchored variant. -/
theorem annularFillL2Step_norm (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K Q : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      let A := roundAnnulus z (r * a) (r * b)
      ∀ (U : Set (Vec d)), A ⊆ U →
      ∀ (ξ : Vec d → ℝ), Measurable ξ → (∀ x, ξ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ K / r) →
      (∀ x ∉ A, classicalGradient ξ x = 0) →
      ∀ (anchor : Option (Set (Vec d))),
        (∀ Z, anchor = some Z → Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧
          volume A ≤ ENNReal.ofReal Q * volume Z) →
      ∀ (Y : Vec d → Vec d), VecMemLp 2 U Y →
        let V := annularFillL2Step hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) ξ anchor Y
        VecMemLp 2 U V ∧ vecLpNorm 2 U V ≤ ENNReal.ofReal C * vecLpNorm 2 U Y := by
  obtain ⟨C₀, hC₀, hcost⟩ := annularNegativePotentialL2_norm hd ha hab
  let c := 1 + Real.sqrt Q
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨1 + K * (c * C₀), le_add_of_nonneg_right (by positivity), ?_⟩
  intro z r hr
  dsimp only
  intro U hAU ξ hξ hRange hg hoff anchor hanchor Y hY
  let A := roundAnnulus z (r * a) (r * b)
  let P := annularNegativePotentialL2 hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) Y
  let P' := match anchor with | none => P | some Z => anchoredFillPotential Z P
  have hYA : GradMemLpOn A 2 Y :=
    fun i => (hY i).mono_measure (Measure.restrict_mono_set volume hAU)
  obtain ⟨hP, hp⟩ := hcost z hr hYA
  have hp' : MemLp P' 2 (volumeOn A) ∧
      eLpNorm P' 2 (volumeOn A) ≤ ENNReal.ofReal c * eLpNorm P 2 (volumeOn A) := by
    cases anchor with
    | none =>
      exact ⟨hP, le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)))⟩
    | some Z =>
      obtain ⟨hZA, hZ₀, hZt, hvol⟩ := hanchor Z rfl
      have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt) hvol
      let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hAt
      refine ⟨hP.sub (memLp_const _), ?_⟩
      have h := anchoredFillPotential_norm (P := P) (p := 2) (by norm_num) hZA hZ₀ hZt
        (by simpa only [ENNReal.ofReal_ofNat] using hP)
      simp only [ENNReal.ofReal_ofNat] at h
      refine h.trans (mul_le_mul_left ?_ _)
      rw [show ENNReal.ofReal c = 1 + ENNReal.ofReal (Real.sqrt Q) from by
        change ENNReal.ofReal (1 + Real.sqrt Q) = _
        rw [ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), ENNReal.ofReal_one]]
      exact add_le_add le_rfl (relative_volume_rpow hQ hZ₀ hZt hvol)
  obtain ⟨hm, hn⟩ := fillFieldStep_norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (isOpen_roundAnnulus ..).measurableSet hAU hξ hRange (div_nonneg hK hr.le) hg hoff hp'.1 hY
  refine ⟨hm, hn.trans ?_⟩
  have hmono : vecLpNorm 2 A Y ≤ vecLpNorm 2 U Y :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hAU)
  have hcancel : (K / r) * (c * (C₀ * r)) = K * (c * C₀) := by
    field_simp
  have hfactor :
      ENNReal.ofReal (K / r) * (ENNReal.ofReal c * ENNReal.ofReal (C₀ * r)) =
        ENNReal.ofReal (K * (c * C₀)) := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (div_nonneg hK hr.le), hcancel]
  calc
    _ ≤ vecLpNorm 2 U Y +
        ENNReal.ofReal (K / r) * (ENNReal.ofReal c * (ENNReal.ofReal (C₀ * r) * vecLpNorm 2 A Y)) :=
      add_le_add le_rfl (mul_le_mul_right
        (hp'.2.trans (mul_le_mul_right hp _)) _)
    _ = vecLpNorm 2 U Y + ENNReal.ofReal (K * (c * C₀)) * vecLpNorm 2 A Y := by
      rw [← mul_assoc (ENNReal.ofReal c), ← mul_assoc (ENNReal.ofReal (K / r)), hfactor]
    _ ≤ vecLpNorm 2 U Y + ENNReal.ofReal (K * (c * C₀)) * vecLpNorm 2 U Y :=
      add_le_add le_rfl (mul_le_mul_right hmono _)
    _ = _ := by
      have hProd : 0 ≤ K * (c * C₀) := by positivity
      rw [ENNReal.ofReal_add zero_le_one hProd, ENNReal.ofReal_one]
      simp only [add_mul, one_mul]

end IsotropicDrift.Construction

end
