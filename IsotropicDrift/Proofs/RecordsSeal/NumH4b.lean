/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsSeal.ScalesBasic
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.records`, step 10: the numerics of (H4)(b) (Section 13)

`ε_t L_t^{-5/4} ≥ r_n^{-1.64τ}/C₀`, so that for a constant `C`, `|C| r^{-.17τ} ≤ 1/2` and
`4|C| r^{-2.19τ} ≤ ε_t L_t^{-5/4}` for large scales.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The numerics of (H4)(b). -/
theorem forParameters_H4b_numerics (C : ℝ) : ForParameters fun p : ConstructionParams d =>
    ∀ n : ℕ, |C| * p.S.r n ^ (-(0.17 * p.K.tau p.α)) ≤ 1 / 2 ∧
      4 * (|C| * p.S.r n ^ (-(2.19 * p.K.tau p.α))) ≤
        p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
  apply forParameters_of_baseThreshold
  intro K E a ha had
  have ht := K.tau_pos ha
  have htm := K.tau_bounds (α := a) |>.1
  obtain ⟨M₁, hM₁⟩ := ScaleParameters.eventually_const_le_r_rpow K ha (2 * |C|)
    (show 0 < 0.17 * K.tau a by positivity)
  set c0 : ℝ := (3 : ℝ) ^ (-(5 / 4 : ℝ)) with hc0
  set c1 : ℝ := (3 : ℝ) ^ (-(13 * K.tau a / 8)) with hc1
  have hc0p : 0 < c0 := Real.rpow_pos_of_pos (by norm_num) _
  have hc1p : 0 < c1 := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨M₂, hM₂⟩ := ScaleParameters.eventually_const_le_r_rpow K ha
    (4 * |C| * 10 ^ 4 / (c0 * c1) + 1) (show 0 < 0.55 * K.tau a by positivity)
  refine ⟨max 40 (max M₁ M₂), fun S hS _ _ _ _ n => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hM1 : M₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hM2 : M₂ ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have hr := hierarchy_radius_pos S n
  have hr1 := hierarchy_radius_one_le S n
  refine ⟨?_, ?_⟩
  · have h1 := hM₁ S hM1 n
    have : S.r n ^ (-(0.17 * K.tau a)) = (S.r n ^ (0.17 * K.tau a))⁻¹ := Real.rpow_neg hr.le _
    rw [this, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [h1]
  · have hR := hr
    set R := S.r n with hRdef
    have hT0 := hierarchy_radius_pos S (n + 1)
    set T := S.r (n + 1) with hTdef
    -- `T ≤ 3 R^{1 + τ/2}`
    have hT1 : T ≤ 3 * R ^ (1 + K.tau a / 2) := by
      have h := (repair_entrance_ratio S h40 n).2
      have hLn : S.bigL n = T / R := rfl
      rw [hLn, div_le_iff₀ hr] at h
      calc T ≤ 3 * R ^ (K.tau a / 2) * R := h
        _ = _ := by rw [add_comm, Real.rpow_add hr, Real.rpow_one]; ring
    have hL : S.bigL (n + 1) ≤ 3 * T ^ (K.tau a / 2) := (repair_entrance_ratio S h40 (n + 1)).2
    have hL0 : 0 < S.bigL (n + 1) := div_pos (hierarchy_radius_pos S _) hT0
    have hLneg := Real.rpow_le_rpow_of_nonpos hL0 hL (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
    have hLneg' : (3 * T ^ (K.tau a / 2)) ^ (-(5 / 4 : ℝ)) = c0 * T ^ (-(5 * K.tau a / 8)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le]
      congr 2; ring
    have hE : S.eps (n + 1) = T ^ (-K.tau a) / 10 ^ 4 := rfl
    have hTT : T ^ (-(13 * K.tau a / 8)) ≥ c1 * R ^ (-(1.64 * K.tau a)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hT0 hT1 (show -(13 * K.tau a / 8) ≤ 0 by linarith only [ht])
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le] at h1
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_left ?_ hc1p.le
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith only [ht, htm])
    have hEE : S.eps (n + 1) * S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) ≥
        c0 * c1 / 10 ^ 4 * R ^ (-(1.64 * K.tau a)) := by
      rw [hE]
      have h1 : T ^ (-K.tau a) * T ^ (-(5 * K.tau a / 8)) = T ^ (-(13 * K.tau a / 8)) := by
        rw [← Real.rpow_add hT0]; congr 1; ring
      calc c0 * c1 / 10 ^ 4 * R ^ (-(1.64 * K.tau a)) =
            (c0 * (c1 * R ^ (-(1.64 * K.tau a)))) / 10 ^ 4 := by ring
        _ ≤ (c0 * T ^ (-(13 * K.tau a / 8))) / 10 ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTT hc0p.le) (by positivity)
        _ = T ^ (-K.tau a) / 10 ^ 4 * (c0 * T ^ (-(5 * K.tau a / 8))) := by
            rw [← h1]; ring
        _ ≤ _ := by
            rw [← hLneg']
            exact mul_le_mul_of_nonneg_left hLneg (by positivity)
    have h2 := hM₂ S hM2 n
    have hsplit : R ^ (-(2.19 * K.tau a)) = R ^ (-(1.64 * K.tau a)) * (R ^ (0.55 * K.tau a))⁻¹ := by
      rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]; congr 1; ring
    have hp := Real.rpow_pos_of_pos hr (-(1.64 * K.tau a))
    have hq := Real.rpow_pos_of_pos hr (0.55 * K.tau a)
    refine le_trans ?_ hEE
    rw [hsplit]
    have h3 : 4 * |C| * 10 ^ 4 / (c0 * c1) ≤ R ^ (0.55 * K.tau a) := by linarith only [h2]
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : 4 * |C| * 10 ^ 4 ≤ R ^ (0.55 * K.tau a) * (c0 * c1) := by linarith only [h3]
    have : 4 * (|C| * (R ^ (-(1.64 * K.tau a)) * (R ^ (0.55 * K.tau a))⁻¹)) =
        (4 * |C| * 10 ^ 4) * (R ^ (-(1.64 * K.tau a)) / R ^ (0.55 * K.tau a)) / 10 ^ 4 := by
      field_simp
    rw [this]
    have h5 : (4 * |C| * 10 ^ 4) * (R ^ (-(1.64 * K.tau a)) / R ^ (0.55 * K.tau a)) / 10 ^ 4 ≤
        (R ^ (0.55 * K.tau a) * (c0 * c1)) * (R ^ (-(1.64 * K.tau a)) / R ^ (0.55 * K.tau a)) / 10 ^ 4 := by
      gcongr
    refine h5.trans (le_of_eq ?_)
    field_simp

end IsotropicDrift.Construction.RecordsSeal

end
