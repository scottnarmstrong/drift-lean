/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
import IsotropicDrift.Foundations.DirichletCore.RadiusEnvelope
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Small label radii and the constitutive error parameter

The paper, Section 15.
-/

public section

open Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem delta_le_tau_div_hundred {K : DimensionalConstants d} {α : ℝ}
    (hd : 3 ≤ d) (hα : 1 < α) : K.delta α ≤ K.tau α / 100 := by
  let τ := K.tau α
  have ht := K.tau_pos hα
  have ht' : τ ≤ 1 := (K.tau_bounds (α := α)).1.trans (by norm_num)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [K.delta_eq]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right ht' ht.le
  have h' := mul_le_mul_of_nonneg_left hd' ht.le
  nlinarith only [h, h', ht]

/-- At sufficiently large base, the radius and theta bounds of e.end.scales
follow from the two stage exponent bounds proved in StageScale. -/
theorem exists_dirichlet_constitutive_scales (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    ∃ b₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → b₀ ≤ p.S.mBase →
    ∀ (m N : ℕ), 1 ≤ N →
      (m : ℝ) ≤ (1 + K.tau α) * p.S.m N →
      (p.S.m N : ℝ) ≤ (1 + K.tau α) * p.S.m (N - 1) →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy p.S N H →
      ∀ U : Set (Vec d),
      let R : ℝ := 3 ^ m
      let l := p.S.r N
      let q := p.S.r (N - 1)
      let rStar := q ^ (-(2.25 * K.tau α)) * l
      let u := uStar H U
      0 ≤ u ∧ u ≤ rStar ∧ 1 ≤ rStar ∧
        22 * R ^ (K.delta α) * rStar < l ∧
        R ^ (K.delta α / 2) * Real.sqrt ((1 + u) / l) ≤ Real.sqrt (l / R) := by
  let τ := K.tau α
  let δ := K.delta α
  have ht := K.tau_pos hα
  have ht' := (K.tau_bounds (α := α)).1
  have hδ : 0 ≤ δ := by dsimp only [δ]; rw [K.delta_eq]; positivity
  have hδ' : δ ≤ τ / 100 := delta_le_tau_div_hundred hd hα
  obtain ⟨b₀, hb⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 23 (half_pos ht)
  refine ⟨b₀, ?_⟩
  rintro ⟨K', E, α', S, η, Λ⟩ hK hA
  dsimp only at hK hA
  subst K' α'
  intro hbase m N hN h1 h2 H hH U R l q rStar u
  obtain ⟨hStar, _, huStar⟩ := stage_expanded_radius_le hH hN U
  change 1 ≤ rStar at hStar
  change u ≤ rStar at huStar
  have hu₀ : 0 ≤ u := uStar_nonneg hH
  have hR : 0 < R := by dsimp only [R]; positivity
  have hl : 0 < l := by dsimp only [l, ScaleParameters.r]; positivity
  have hq : 0 < q := by dsimp only [q, ScaleParameters.r]; positivity
  have hq₁ : 1 ≤ q := by dsimp only [q, ScaleParameters.r]; exact one_le_pow₀ (by norm_num)
  have hbq : 23 ≤ q ^ (τ / 2) := hb S hbase (N - 1)
  have hmprev : (0 : ℝ) ≤ S.m (N - 1) := Nat.cast_nonneg _
  have hτ₁ : 1 + τ ≤ 1.1 := by dsimp only [τ]; linarith only [ht']
  have hp : (S.m N : ℝ) ≤ 1.1 * S.m (N - 1) :=
    h2.trans (mul_le_mul_of_nonneg_right hτ₁ hmprev)
  have hm₂ : (m : ℝ) ≤ 2 * S.m (N - 1) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    have h := mul_le_mul_of_nonneg_right hτ₁ (show 0 ≤ (1.1 : ℝ) * S.m (N - 1) by positivity)
    linarith only [h, hmprev]
  have hdiff : (m : ℝ) - S.m N ≤ (1.1 * τ) * S.m (N - 1) := by
    have h := mul_le_mul_of_nonneg_left hp ht.le
    linarith only [h1, h]
  have hδbound {s : ℝ} (hs : 0 ≤ s) : R ^ s ≤ q ^ (2 * s) := by
    dsimp only [R, q, ScaleParameters.r]
    rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_natCast (3 : ℝ) (S.m (N - 1)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    have h := mul_le_mul_of_nonneg_right hm₂ hs
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [h])
  have hrdiv : R / l ≤ q ^ (1.1 * τ) := by
    dsimp only [R, l, q, ScaleParameters.r]
    rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_natCast (3 : ℝ) (S.m N),
      ← Real.rpow_natCast (3 : ℝ) (S.m (N - 1)), ← Real.rpow_sub (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hdiff])
  have hSmall : 22 * R ^ δ * rStar < l := by
    have h := hδbound hδ
    have hmul : 22 * R ^ δ < q ^ (2.25 * τ) := by
      calc
        _ ≤ 22 * q ^ (2 * δ) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ < q ^ (τ / 2) * q ^ (2 * δ) :=
          mul_lt_mul_of_pos_right ((by norm_num : (22 : ℝ) < 23).trans_le hbq)
            (Real.rpow_pos_of_pos hq _)
        _ ≤ _ := by
          rw [← Real.rpow_add hq]
          exact Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith only [hδ', ht])
    dsimp only [rStar]
    rw [← mul_assoc, Real.rpow_neg hq.le]
    have hpow := Real.rpow_pos_of_pos hq (2.25 * τ)
    have hmid : 22 * R ^ δ * (q ^ (2.25 * τ))⁻¹ < 1 :=
      (mul_inv_lt_iff₀ hpow).mpr (by simpa only [one_mul] using hmul)
    exact (mul_lt_mul_of_pos_right hmid hl).trans_eq (one_mul _)
  have hRoot : Real.sqrt ((1 + u) / l) ≤ 2 * q ^ (-(1.125 * τ)) := by
    have he : (q ^ (-(1.125 * τ))) ^ (2 : ℕ) = q ^ (-(2.25 * τ)) := by
      rw [← Real.rpow_natCast (q ^ (-(1.125 * τ))) 2, ← Real.rpow_mul hq.le]
      congr 1
      norm_num
      ring
    have hval : (1 + u) / l ≤ 2 * q ^ (-(2.25 * τ)) := by
      apply (div_le_iff₀ hl).mpr
      change 1 + u ≤ _
      have h := add_le_add hStar huStar
      exact h.trans_eq (by dsimp only [rStar]; ring)
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (Real.rpow_nonneg hq.le _))).mpr
    rw [mul_pow, he]
    exact hval.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq.le _))
  have hMedium : R ^ (δ / 2) ≤ q ^ δ := by
    have h := hδbound (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 2))
    rwa [show 2 * (δ / 2) = δ by ring] at h
  have hLow : q ^ (-(0.55 * τ)) ≤ Real.sqrt (l / R) := by
    have he : (q ^ (-(0.55 * τ))) ^ (2 : ℕ) = q ^ (-(1.1 * τ)) := by
      rw [← Real.rpow_natCast (q ^ (-(0.55 * τ))) 2, ← Real.rpow_mul hq.le]
      congr 1
      norm_num
      ring
    apply (Real.le_sqrt (Real.rpow_nonneg hq.le _) (div_nonneg hl.le hR.le)).mpr
    rw [he, Real.rpow_neg hq.le, ← inv_div]
    exact inv_anti₀ (div_pos hR hl) hrdiv
  refine ⟨hu₀, huStar, hStar, hSmall, ?_⟩
  calc
    _ ≤ q ^ δ * (2 * q ^ (-(1.125 * τ))) :=
      mul_le_mul hMedium hRoot (Real.sqrt_nonneg _) (Real.rpow_nonneg hq.le _)
    _ = 2 * q ^ (δ - 1.125 * τ) := by
      rw [mul_left_comm, ← Real.rpow_add hq, sub_eq_add_neg]
    _ ≤ q ^ (τ / 2) * q ^ (δ - 1.125 * τ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 23).trans hbq) (Real.rpow_nonneg hq.le _)
    _ ≤ q ^ (-(0.55 * τ)) := by
      rw [← Real.rpow_add hq]
      exact Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith only [hδ', ht])
    _ ≤ _ := hLow

end IsotropicDrift.Foundations.DirichletCore
