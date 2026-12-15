/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-! # Base-scale margins for the contact estimate (Section 14) -/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem contact_weight_scalar {H U q : ℝ} (hH : 1 ≤ H) (hU : 0 ≤ U) {j h : ℕ}
    (hj : j ≤ h + 9) (hq : q ≤ 100 * (j + 1 : ℝ) ^ 2 * U) :
    H ^ (5 * q) ≤ (2 : ℝ) ^ ((500 * U * (Real.log H / Real.log 2)) * ((h : ℝ) + 10) ^ 2) := by
  have hpos : 0 < H := zero_lt_one.trans_le hH
  have ht : (j : ℝ) + 1 ≤ (h : ℝ) + 10 := by
    have hh : (j : ℝ) ≤ (h : ℝ) + 9 := by exact_mod_cast hj
    linarith only [hh]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) + 1) ht 2
  have hq' := hq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 100)) hU)
  calc
    _ ≤ H ^ (5 * (100 * ((h : ℝ) + 10) ^ 2 * U)) :=
      Real.rpow_le_rpow_of_exponent_le hH (mul_le_mul_of_nonneg_left hq' (by norm_num))
    _ = _ := by
      rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
      ring

/-- At sufficiently large base scales the separation margin, witness rounding margin,
and the two powers used in the contact tail all hold. -/
theorem contact_scale_threshold (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      (0 < (K.upsilon α : ℝ) * K.delta1 α) ∧
      (∀ h, Real.sqrt d ≤ S.r h) ∧
      (∀ h, 12 ≤ S.r h ^ (2.25 * K.tau α)) ∧
      (∀ h, (2 : ℝ) ≤ S.r h ^ (((K.upsilon α : ℝ) * K.delta1 α) / 4)) ∧
      ∀ (j h : ℕ) (q : ℝ), j ≤ h + 9 → q ≤ 100 * (j + 1 : ℝ) ^ 2 * K.upsilon α →
        (2 * K.cShell) ^ (5 * q) ≤ S.r h ^ (((K.upsilon α : ℝ) * K.delta1 α) / 8) := by
  let D := (K.upsilon α : ℝ) * K.delta1 α
  let H := 2 * K.cShell
  let C := 500 * (K.upsilon α : ℝ) * (Real.log H / Real.log 2)
  have hH : 1 ≤ H := by unfold H; linarith only [K.two_le_cShell]
  have hD : 0 < D := by
    have hb := K.upsilon_bounds hd hα
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact (by positivity : (0 : ℝ) < 4 * 10 ^ 5 * d).trans_le (hb.2.2.1.trans hb.2.1)
  obtain ⟨M₁, h₁⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    (Real.sqrt d) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M₂, h₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 12
    (mul_pos (by norm_num : (0 : ℝ) < 2.25) (K.tau_pos hα))
  obtain ⟨M₃, h₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 2
    (div_pos hD (by norm_num : (0 : ℝ) < 4))
  obtain ⟨M₄, h₄⟩ := ScaleParameters.eventually_two_rpow_stage_le_r_rpow K hα C
    (div_pos hD (by norm_num : (0 : ℝ) < 8))
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun S hm => ⟨hD, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    simpa only [Real.rpow_one] using h₁ S (by omega) h
  · exact h₂ S (by omega)
  · exact h₃ S (by omega)
  · intro j h q hj hq
    exact (contact_weight_scalar hH (Nat.cast_nonneg _) hj hq).trans (h₄ S (by omega) h)

/-- The root radius of a hole is small compared with the stage mesh, as required for
rounding its center to a witness (Section 11). -/
theorem contact_root_radius_le {p : ConstructionParams d} {n : ℕ}
    {L : Set (Label d)} {D : Hole d}
    (hH : IsAdmissibleHierarchy p.S n L)
    (hsmall : ∀ h, 12 ≤ p.S.r h ^ (2.25 * p.K.tau p.α))
    (hroot : ∃ β ∈ L, D.rootRadius = 3 * (cRad d * β.radius)) :
    D.rootRadius ≤ p.S.r n / 4 := by
  obtain ⟨β, hβ, he⟩ := hroot
  have hr := hierarchy_radius_pos p.S (β.generation - 1)
  have hpow : p.S.r (β.generation - 1) ^ (-(2.25 * p.K.tau p.α)) ≤ (1 / 12 : ℝ) := by
    rw [Real.rpow_neg hr.le, one_div]
    exact inv_anti₀ (by norm_num) (hsmall _)
  have hg := hierarchy_radius_mono p.S (hH.1.1 β hβ).2.2
  rw [he]
  calc
    _ ≤ 3 * (p.S.r (β.generation - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r β.generation) :=
      mul_le_mul_of_nonneg_left (hH.2.2.1 β hβ).2 (by norm_num)
    _ ≤ 3 * ((1 / 12) * p.S.r β.generation) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (hierarchy_radius_pos p.S _).le) (by norm_num)
    _ ≤ _ := by linarith only [hg]

end IsotropicDrift.Construction
