/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-! # The uniform strip width in the contraction gluing estimate (Section 10) -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem radius_succ_le {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) : S.r (n + 1) ≤ 3 * S.r n ^ (1.01 : ℝ) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hceil : S.m (n + 1) = ⌈(1 + K.tau α / 2) * (S.m n : ℝ)⌉₊ := rfl
  have hm : (0 : ℝ) ≤ S.m n := Nat.cast_nonneg _
  have harg : 0 ≤ (1 + K.tau α / 2) * (S.m n : ℝ) := by positivity
  have he : (S.m (n + 1) : ℝ) ≤ 1 + 1.01 * S.m n := by
    rw [hceil]
    have hmul := mul_le_mul_of_nonneg_right
      (show 1 + K.tau α / 2 ≤ 1.01 by linarith only [hτ]) hm
    linarith only [Nat.ceil_lt_add_one harg, hmul]
  change (3 : ℝ) ^ S.m (n + 1) ≤ 3 * ((3 : ℝ) ^ S.m n) ^ (1.01 : ℝ)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  conv_rhs => lhs; rw [← Real.rpow_one (3 : ℝ)]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_comm (S.m n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

private theorem hierarchy_hat_radius_le {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H)
    {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ 3 * S.r β.generation ^ (1 - 2.1 * K.tau α) := by
  let τ := K.tau α
  have ht : 0 < τ := K.tau_pos S.one_lt_alpha
  have hτ : τ ≤ 1 / 128 := K.tau_bounds.1
  let k := β.generation
  have hk : 9 ≤ k := (hH.1.1 β hβ).2.1
  let r := S.r k
  let s := S.r (k - 1)
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hs : 1 ≤ s := by dsimp [s, ScaleParameters.r]; exact one_le_pow₀ (by norm_num)
  have hstep : r ≤ 3 * s ^ (1.01 : ℝ) := by
    have h := radius_succ_le S (k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    exact h
  have hpow : r ^ (2.1 * τ) ≤ 3 * s ^ (2.25 * τ) := calc
    _ ≤ (3 * s ^ (1.01 : ℝ)) ^ (2.1 * τ) := Real.rpow_le_rpow hr.le hstep (by positivity)
    _ = (3 : ℝ) ^ (2.1 * τ) * s ^ (1.01 * (2.1 * τ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg (zero_le_one.trans hs) _),
        ← Real.rpow_mul (zero_le_one.trans hs)]
    _ ≤ 3 * s ^ (2.25 * τ) := by
      have h₁ : (3 : ℝ) ^ (2.1 * τ) ≤ 3 := by
        conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτ])
      have h₂ : s ^ (1.01 * (2.1 * τ)) ≤ s ^ (2.25 * τ) :=
        Real.rpow_le_rpow_of_exponent_le hs (by linarith only [ht])
      exact mul_le_mul h₁ h₂ (Real.rpow_nonneg (zero_le_one.trans hs) _) (by norm_num)
  have h₀ : s ^ (-(2.25 * τ)) ≤ 3 * r ^ (-(2.1 * τ)) := by
    rwa [Real.rpow_neg (zero_le_one.trans hs), Real.rpow_neg hr.le, le_mul_inv_iff₀
      (Real.rpow_pos_of_pos hr _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _),
      mul_comm _ (3 : ℝ)]
  calc
    _ ≤ s ^ (-(2.25 * τ)) * r := (hH.2.2.1 β hβ).2
    _ ≤ (3 * r ^ (-(2.1 * τ))) * r := mul_le_mul_of_nonneg_right h₀ hr.le
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one hr.ne', add_comm (-(2.1 * τ)), sub_eq_add_neg]

private theorem cast_succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 1)
    linarith only [ih, h]

/-- At sufficiently large base scale, detector widths and total marked-closure
displacement are bounded by the strip width of (Section 10). -/
theorem eventually_hierarchy_strip_width (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      ∀ H : Set (Label d), IsAdmissibleHierarchy S n H →
      let b := S.r n ^ (1 - 1.95 * K.tau α)
      (∀ β ∈ H, K.rSep * β.radius + 4 * (cRad d * β.radius) ≤ b) ∧
        36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k ≤ b := by
  let τ := K.tau α
  have ht : 0 < τ := K.tau_pos hα
  have hτ : τ ≤ 1 / 128 := K.tau_bounds.1
  have hRad : 0 < cRad d := by unfold cRad; positivity
  have hSep : 0 ≤ K.rSep / cRad d + 4 := by
    have hp := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hRad.le).trans K.rSep_ge
    positivity
  let C := max (3 * (K.rSep / cRad d + 4)) 108
  obtain ⟨m₁, hm₁⟩ := ScaleParameters.eventually_const_le_r_rpow K hα C (s := 0.075 * τ) (by positivity)
  obtain ⟨m₂, hm₂⟩ := ScaleParameters.eventually_stage_pow_le_r_rpow K hα 2
    (s := 0.075 * τ) (by positivity)
  refine ⟨max m₁ m₂, fun S hS n H hH => ?_⟩
  let r := S.r n
  let z := r ^ (1 - 2.1 * τ)
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hz : 0 ≤ z := Real.rpow_nonneg hr.le _
  have hnr : ∀ β ∈ H, cRad d * β.radius ≤ 3 * z := by
    intro β hβ
    have hgen : β.generation ≤ n := (hH.1.1 β hβ).2.2
    exact (hierarchy_hat_radius_le S hH hβ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by unfold ScaleParameters.r; positivity) (holeScale_radius_mono S hgen)
        (by linarith only [hτ])) (by norm_num))
  have hMax (k : ℕ) : markedMaxRadius H k ≤ 3 * z := by
    unfold markedMaxRadius
    rcases (Set.eq_empty_or_nonempty {β ∈ H | β.generation = k}) with he | hne
    · rw [he, Set.image_empty, Real.sSup_empty]
      positivity
    · exact csSup_le (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact hnr β hβ.1)
  have hC := hm₁ S ((le_max_left _ _).trans hS) n
  have hn := hm₂ S ((le_max_right _ _).trans hS) n
  have hdom : C * ((n : ℝ) + 1) * z ≤ r ^ (1 - 1.95 * τ) := by
    calc
      _ ≤ (r ^ (0.075 * τ) * r ^ (0.075 * τ)) * z := by
        apply mul_le_mul_of_nonneg_right _ hz
        exact mul_le_mul hC ((cast_succ_le_two_pow n).trans hn) (by positivity)
          (Real.rpow_nonneg hr.le _)
      _ = _ := by
        unfold z
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1
        ring
  have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 108).trans (le_max_right _ _)
  refine ⟨fun β hβ => ?_, ?_⟩
  · calc
      _ = (K.rSep / cRad d + 4) * (cRad d * β.radius) := by field_simp
      _ ≤ (K.rSep / cRad d + 4) * (3 * z) := mul_le_mul_of_nonneg_left (hnr β hβ) hSep
      _ ≤ C * z := by
        rw [← mul_assoc, mul_comm _ (3 : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hz
      _ ≤ C * ((n : ℝ) + 1) * z := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))) hz
      _ ≤ _ := hdom
  · have hc : ((Finset.Icc 9 n).card : ℝ) ≤ (n : ℝ) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      have h := Finset.card_le_card (show Finset.Icc 9 n ⊆ Finset.range (n + 1) from by
        intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
      rw [Finset.card_range] at h
      exact_mod_cast h
    calc
      _ ≤ 36 * ∑ _k ∈ Finset.Icc 9 n, 3 * z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hMax k) (by norm_num)
      _ = 108 * ((Finset.Icc 9 n).card : ℝ) * z := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ C * ((n : ℝ) + 1) * z := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hc (Nat.cast_nonneg _) hC₀) hz
      _ ≤ _ := hdom

/-- A fixed reference-matrix factor can be absorbed in the error term of
(Section 10) uniformly in the stage. -/
theorem eventually_scaled_gluing_error (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      B * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 10 := by
  let τ := K.tau α
  have ht : 0 < τ := K.tau_pos hα
  have ht' : τ ≤ 1 := K.tau_bounds.1.trans (by norm_num)
  obtain ⟨m, hm⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    (3 * B * 100000) (s := 0.59 * τ) (by positivity)
  refine ⟨m, fun S hS n => ?_⟩
  let r := S.r n
  let T := S.r (n + 1)
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hT : 0 < T := by dsimp [T, ScaleParameters.r]; positivity
  have hTpow : T ^ τ ≤ 3 * r ^ (1.01 * τ) := by
    calc
      _ ≤ (3 * r ^ (1.01 : ℝ)) ^ τ :=
        Real.rpow_le_rpow hT.le (radius_succ_le S n) ht.le
      _ = (3 : ℝ) ^ τ * r ^ (1.01 * τ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ht').trans_eq
          (Real.rpow_one 3)) (Real.rpow_nonneg hr.le _)
  have ha := hm S hS n
  change 3 * B * 100000 ≤ r ^ (0.59 * τ) at ha
  have hbudget : 3 * B * r ^ (-(0.59 * τ)) ≤ 1 / 100000 := by
    rw [Real.rpow_neg hr.le]
    have hp := Real.rpow_pos_of_pos hr (0.59 * τ)
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith only [ha]
  have hmain : (B * r ^ (-(1.6 * τ))) * T ^ τ ≤ 1 / 100000 := by
    calc
      _ ≤ (B * r ^ (-(1.6 * τ))) * (3 * r ^ (1.01 * τ)) :=
        mul_le_mul_of_nonneg_left hTpow (mul_nonneg hB (Real.rpow_nonneg hr.le _))
      _ = (3 * B) * (r ^ (-(1.6 * τ)) * r ^ (1.01 * τ)) := by ring
      _ = 3 * B * r ^ (-(0.59 * τ)) := by
        rw [← Real.rpow_add hr, show -(1.6 * τ) + 1.01 * τ = -(0.59 * τ) by ring]
      _ ≤ _ := hbudget
  calc
    _ ≤ (1 / 100000) / (T ^ τ) := (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr hmain
    _ = _ := by
      change (1 / 100000) / (T ^ τ) = T ^ (-τ) / 10 ^ 4 / 10
      rw [Real.rpow_neg hT.le]
      ring

end IsotropicDrift.Construction
