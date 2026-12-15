/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-! # The label radius and hole room bounds in Step 1 of Section 12 -/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem radius_pos (S : ScaleParameters K α) (n : ℕ) : 0 < S.r n := by
  unfold ScaleParameters.r
  positivity

private theorem scale_ratio_upper (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hi := ((Scales.entrance_a ht K.tau_bounds.1 hm).1 (n + 2)).2
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  rw [Scales.radius, Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle] at hi
  simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent,
    ScaleParameters.bigL, div_eq_mul_inv, Nat.add_assoc] using hi

private theorem radius_product_bound (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1) ≤ 3 * S.r n ^ (1 - 1.75 * K.tau α) := by
  have hL := scale_ratio_upper S hm n
  unfold ScaleParameters.bigL at hL
  have h := (div_le_iff₀ (radius_pos S n)).mp hL
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (radius_pos S n).le _)).trans_eq
  have ht := radius_pos S n
  calc
    _ = 3 * (S.r n ^ (-(2.25 * K.tau α)) * S.r n ^ (K.tau α / 2) * S.r n) := by ring
    _ = _ := by
      nth_rw 3 [← Real.rpow_one (S.r n)]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 2
      ring

/-- Step 1(a), the common radius bound for labels in the new hierarchy. -/
theorem label_expanded_radius_le (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S (n + 1) H) {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ 3 * S.r n ^ (1 - 1.75 * K.tau α) := by
  have hg := (hH.1.1 β hβ).2
  calc
    _ ≤ S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation := (hH.2.2.1 β hβ).2
    _ ≤ S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1) := by
      simpa only [Nat.add_sub_cancel] using oldRadius_mono S (show 1 ≤ β.generation by omega) hg.2
    _ ≤ _ := radius_product_bound S hm n

/-- The minimum age-one base increment pays the extension of a hole of the previous stage.
The numerical threshold is weaker than the margin used in Section 12. -/
theorem previous_holes_have_room (c : RepairCtx d) (hd : 0 < d) (hm : 40 ≤ c.p.S.mBase)
    (m : ℕ) (hlarge : 40 ≤ c.p.S.r m ^ (1.75 * c.p.K.tau c.p.α))
    (hH : IsAdmissibleHierarchy c.p.S (m + 1) (c.st (m + 1)).labels)
    (hroot : ∀ D ∈ c.holes (m + 1),
      (∃ β ∈ (c.st (m + 1)).labels, D.rootRadius = 3 * (cRad d * β.radius)) ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius)) :
    ∃ B : ℝ, 0 ≤ B ∧ 2.86 * B ≤ 0.01 * c.bRad m ∧
      ∀ D ∈ c.holes (m + 1),
        D.rootRadius ≤ B ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  let r := c.p.S.r m
  let a := 1.75 * c.p.K.tau c.p.α
  have hr : 0 < r := radius_pos _ _
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    rw [one_pow]
    exact_mod_cast hd
  have hsize : r ^ (1 - a) ≤ r / 40 := by
    rw [Real.rpow_sub hr, Real.rpow_one]
    exact div_le_div_of_nonneg_left hr.le (by norm_num) hlarge
  refine ⟨9 * r ^ (1 - a), by positivity, ?_, ?_⟩
  · have hpay := mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 2.86 * 9)
    have hsr := mul_le_mul_of_nonneg_right hs hr.le
    change 2.86 * (9 * r ^ (1 - a)) ≤ 0.01 * (66 * Real.sqrt (d : ℝ) * r)
    linarith only [hpay, hsr, hr]
  · intro D hD
    obtain ⟨⟨β, hβ, he⟩, hcar⟩ := hroot D hD
    have hβr := label_expanded_radius_le c.p.S hm hH hβ
    have hR : cRad d * β.radius ≤ 3 * r ^ (1 - a) := hβr
    refine ⟨?_, hcar⟩
    rw [he]
    linarith only [hR]

end IsotropicDrift.Construction

end
