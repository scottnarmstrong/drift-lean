/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.NSub
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-!
# Scale margins for the records of `p.update`, Step 4 (Section 11)

Two conditions on the base scale carry all the numerical comparisons of the records (R1)–(R7):
the cap margin `2000 √d N_{n+8} ≤ r_n^{τ/(20 d)}` and the constant margin
`2400 C_rad ≤ r_n^{.05 τ}`.
-/

public section

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The stage exponents are monotone. -/
theorem exponent_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

private theorem cSharp_nonneg' (S : ScaleParameters K α) : 0 ≤ K.cSharp α := by
  have ht := K.tau_pos S.one_lt_alpha
  have hsep : 0 ≤ K.rSep := (show 0 ≤ 24 * cRad d by unfold cRad; positivity).trans K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hsep])
  unfold DimensionalConstants.cSharp
  positivity

/-- The caps are monotone. -/
theorem capN_monotone (S : ScaleParameters K α) : Monotone S.capN := by
  intro i j hij
  unfold ScaleParameters.capN
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (exponent_mono S (Nat.add_le_add_right hij 1))) (cSharp_nonneg' S))

private theorem capN_eight_le (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    (S.capN (n + 8) : ℝ) ≤ (1.8 * K.cSharp α + 1) * (S.m n : ℝ) := by
  have h₁ := (ScaleParameters.capN_lt S hm n).1
  have h₂ := (ScaleParameters.capN_lt S hm (n + 4)).1
  have hmono : (S.m (n + 4) : ℝ) ≤ S.m (n + 5) :=
    Nat.cast_le.mpr (exponent_mono S (by omega))
  have h9 : (S.m (n + 9) : ℝ) ≤ 1.8 * S.m n := by
    have h0 : (0 : ℝ) ≤ S.m n := Nat.cast_nonneg _
    rw [show n + 4 + 5 = n + 9 by omega] at h₂
    linarith only [h₁, h₂, hmono, h0]
  have h1m : (1 : ℝ) ≤ S.m n := by
    have h : 1 ≤ S.m n := by
      have hb : S.mBase ≤ S.m n := by
        simp only [ScaleParameters.m, mShifted_eq_exponent]
        exact (Nat.le_add_right _ _).trans
          (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase _)
      exact S.one_le_mBase.trans hb
    exact_mod_cast h
  have hc := cSharp_nonneg' S
  have hceil : (S.capN (n + 8) : ℝ) < K.cSharp α * (S.m (n + 9) : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc (Nat.cast_nonneg _))
  have hp := mul_le_mul_of_nonneg_left h9 hc
  linarith only [hceil, hp, h1m]

/-- Both margins hold at all large base scales. -/
theorem scale_margins (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      40 ≤ S.mBase ∧
      (∀ n, 2000 * Real.sqrt d * (S.capN (n + 8) : ℝ) ≤ S.r n ^ (K.tau α / (20 * d))) ∧
      (∀ n, 2400 * cRad d ≤ S.r n ^ (0.05 * K.tau α)) := by
  have ht := K.tau_pos hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < K.tau α / (40 * d) := by positivity
  obtain ⟨M₁, h₁⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1 hs
  obtain ⟨M₂, h₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    (2000 * Real.sqrt d * (1.8 * K.cSharp α + 1)) hs
  obtain ⟨M₃, h₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (2400 * cRad d)
    (show 0 < 0.05 * K.tau α by positivity)
  refine ⟨max 40 (max M₁ (max M₂ M₃)), fun S hS => ?_⟩
  obtain ⟨h40, hM₁, hM₂, hM₃⟩ := by simpa only [max_le_iff] using hS
  refine ⟨h40, fun n => ?_, h₃ S hM₃⟩
  have hr := hierarchy_radius_pos S n
  have hm := h₁ S hM₁ n
  rw [Real.rpow_one] at hm
  calc
    _ ≤ 2000 * Real.sqrt d * ((1.8 * K.cSharp α + 1) * (S.m n : ℝ)) :=
      mul_le_mul_of_nonneg_left (capN_eight_le S h40 n) (by positivity)
    _ = (2000 * Real.sqrt d * (1.8 * K.cSharp α + 1)) * (S.m n : ℝ) := by ring
    _ ≤ S.r n ^ (K.tau α / (40 * d)) * S.r n ^ (K.tau α / (40 * d)) :=
      mul_le_mul (h₂ S hM₂ n) hm (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [← Real.rpow_add hr]
      congr 1
      ring

/-- `1 ≤ √d`. -/
theorem sqrt_one_le (hd : 1 ≤ d) : (1 : ℝ) ≤ Real.sqrt d := by
  rw [Real.one_le_sqrt]
  exact_mod_cast hd

/-- `2 ≤ C_rad`. -/
theorem two_le_cRad (d : ℕ) : (2 : ℝ) ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

section Margins

variable (S : ScaleParameters K α)

/-- `3 ≤ r_n`. -/
theorem three_le_r (n : ℕ) : 3 ≤ S.r n := by
  unfold ScaleParameters.r
  have h : 1 ≤ S.m n := by
    have hb : S.mBase ≤ S.m n := by
      simp only [ScaleParameters.m, mShifted_eq_exponent]
      exact (Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase _)
    exact S.one_le_mBase.trans hb
  calc
    (3 : ℝ) = 3 ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

variable (hd : 3 ≤ d)
  (hcap : ∀ n, 2000 * Real.sqrt d * (S.capN (n + 8) : ℝ) ≤ S.r n ^ (K.tau α / (20 * d)))
include hd hcap

/-- The cap margin in the form `2000 √d N_{n+8} ≤ r_n^{τ/2}`. -/
theorem cap_le_half (n : ℕ) :
    2000 * Real.sqrt d * (S.capN (n + 8) : ℝ) ≤ S.r n ^ (K.tau α / 2) := by
  refine (hcap n).trans (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S n) ?_)
  have ht := K.tau_pos S.one_lt_alpha
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  gcongr
  linarith only [hd3]

/-- `N_{n+8} ≤ r_n`. -/
theorem capN_le_r (n : ℕ) : (S.capN (n + 8) : ℝ) ≤ S.r n := by
  have ht := K.tau_bounds (α := α) |>.1
  have hs := sqrt_one_le (show 1 ≤ d by omega)
  have h := cap_le_half S hd hcap n
  have h' : S.r n ^ (K.tau α / 2) ≤ S.r n := by
    calc
      _ ≤ S.r n ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S n) (by linarith only [ht])
      _ = _ := Real.rpow_one _
  have hN : (0 : ℝ) ≤ S.capN (n + 8) := Nat.cast_nonneg _
  have hc : (S.capN (n + 8) : ℝ) ≤ 2000 * Real.sqrt d * (S.capN (n + 8) : ℝ) :=
    le_mul_of_one_le_left hN (by linarith only [hs])
  exact hc.trans (h.trans h')

/-- `1000 √d N_{n+8} r_n ≤ r_{n+1} / 2`. -/
theorem cap_next (h40 : 40 ≤ S.mBase) (n : ℕ) :
    2000 * Real.sqrt d * (S.capN (n + 8) : ℝ) * S.r n ≤ S.r (n + 1) := by
  rw [repair_radius_next]
  exact mul_le_mul_of_nonneg_right
    ((cap_le_half S hd hcap n).trans (repair_entrance_ratio S h40 n).1)
    (hierarchy_radius_pos S n).le

end Margins

end IsotropicDrift.Construction.UpdateRecords
