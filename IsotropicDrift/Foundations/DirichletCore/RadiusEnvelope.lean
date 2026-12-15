/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Uniform upper radius of stage labels

The paper, Section 15.
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem radius_pos (S : ScaleParameters K α) (j : ℕ) : 0 < S.r j := by
  unfold ScaleParameters.r
  positivity

private theorem radius_mono (S : ScaleParameters K α) : Monotone S.r := by
  intro i j hij
  simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent,
      Scales.radius] using
    (Scales.radius_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
      (Nat.add_le_add_right hij 2)

private theorem radius_step_eq (S : ScaleParameters K α) (j : ℕ) :
    S.r (j + 1) = S.r j * (3 : ℝ) ^ ⌈K.tau α / 2 * (S.m j : ℝ)⌉₊ := by
  have he : S.m (j + 1) = S.m j + ⌈K.tau α / 2 * (S.m j : ℝ)⌉₊ := by
    change ⌈(1 + K.tau α / 2) * (S.m j : ℝ)⌉₊ = _
    have hτ := K.tau_pos S.one_lt_alpha
    rw [add_mul, one_mul, add_comm, Nat.ceil_add_natCast (by positivity), add_comm]
  rw [ScaleParameters.r, he, pow_add]
  rfl

private theorem radius_envelope_eq (S : ScaleParameters K α) (j : ℕ) :
    S.r j ^ (-(2.25 * K.tau α)) * S.r (j + 1) =
      S.r j ^ (1 - 2.25 * K.tau α) * (3 : ℝ) ^ ⌈K.tau α / 2 * (S.m j : ℝ)⌉₊ := by
  rw [radius_step_eq, ← mul_assoc]
  congr 1
  calc
    _ = S.r j ^ (-(2.25 * K.tau α)) * S.r j ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add (radius_pos S j)]
      congr 1
      ring

private theorem radius_upper_monotone (S : ScaleParameters K α) :
    Monotone (fun j => S.r j ^ (-(2.25 * K.tau α)) * S.r (j + 1)) := by
  have hτ := K.tau_pos S.one_lt_alpha
  have hτ₁ := (K.tau_bounds (α := α)).1
  have ht : 0 ≤ 1 - 2.25 * K.tau α := by linarith only [hτ₁]
  intro i j hij
  simp only [radius_envelope_eq]
  have hm : S.m i ≤ S.m j := by
    simpa only [ScaleParameters.m, mShifted_eq_exponent] using
      (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (Nat.add_le_add_right hij 2)
  exact mul_le_mul
    (Real.rpow_le_rpow (radius_pos S i).le (radius_mono S hij) ht)
    (pow_le_pow_right₀ (by norm_num) (Nat.ceil_mono
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))))
    (by positivity) (Real.rpow_nonneg (radius_pos S j).le _)

/-- Every stage label and the constitutive radius u_* are bounded by the
same radius from the preceding stage, as in Section 15. -/
theorem stage_expanded_radius_le {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S N H) (hN : 1 ≤ N) (U : Set (Vec d)) :
    let rStar := p.S.r (N - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r N
    1 ≤ rStar ∧ (∀ β ∈ H, cRad d * β.radius ≤ rStar) ∧ uStar H U ≤ rStar := by
  intro rStar
  have hN' : N - 1 + 1 = N := by omega
  have hPrev : 1 ≤ p.S.r (N - 1) := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have htp := p.K.tau_bounds (α := p.α) |>.1
  have ht : 0 ≤ 1 - 2.25 * p.K.tau p.α := by linarith only [htp]
  have hStar : 1 ≤ rStar := by
    have hpow : 1 ≤ (3 : ℝ) ^ ⌈p.K.tau p.α / 2 * (p.S.m (N - 1) : ℝ)⌉₊ :=
      one_le_pow₀ (by norm_num)
    refine hpow.trans ?_
    have he := radius_envelope_eq p.S (N - 1)
    rw [hN'] at he
    dsimp only [rStar]
    rw [he]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hPrev ht)
  have hLabel (β : Label d) (hb : β ∈ H) : cRad d * β.radius ≤ rStar := by
    obtain ⟨_, hj, hjN⟩ := hH.1.1 β hb
    have he : β.generation - 1 + 1 = β.generation := by omega
    have h := radius_upper_monotone p.S (show β.generation - 1 ≤ N - 1 by omega)
    simp only [he, hN'] at h
    exact (hH.2.2.1 β hb).2.trans h
  refine ⟨hStar, hLabel, ?_⟩
  unfold uStar
  apply Real.sSup_le
  · rintro r ⟨β, hβ, rfl, _⟩
    exact hLabel β hβ
  · exact zero_le_one.trans hStar

end IsotropicDrift.Foundations.DirichletCore
