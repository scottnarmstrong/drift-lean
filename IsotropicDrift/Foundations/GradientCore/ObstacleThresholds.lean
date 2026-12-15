/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import Mathlib.Tactic.FieldSimp

/-! # Smallness requirements on the obstacle family -/

public section

namespace IsotropicDrift.Foundations.GradientCore

open Construction

/-- The contrast, separation and volume thresholds of
Section 8. Each of the three terms left after choosing
K is bounded by a quarter of the large-scale budget and by epsilon^(1/4). -/
theorem exists_obstacle_thresholds {d : ℕ} (hd : 0 < d)
    {ψ K ε Cᵦ : ℝ} (hψ : 0 < ψ) (hε : 0 < ε) (hCᵦ : 0 < Cᵦ)
    (hlarge : Cᵦ * K ^ (-1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (10 * ψ / 3) ^ ((d : ℝ) / 2)) :
    ∃ cStar ρStar vStar : ℝ, 0 < cStar ∧ 0 < ρStar ∧ 0 < vStar ∧
      max (2 * K + 2) (max (1 + 32 / ε) (6 * (cRad d * cAttach d) + 2)) ≤ ρStar ∧
      ∀ cEff ρ v : ℝ, cEff ≤ cStar → ρStar ≤ ρ → 0 ≤ v → v ≤ vStar →
        Cᵦ * (cEff + K ^ (-1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ)) ≤
          (10 * ψ / 3) ^ ((d : ℝ) / 2) ∧
        Cᵦ * (cEff + ε ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ)) ≤
          4 * Cᵦ * ε ^ (1 / 4 : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let X := (10 * ψ / 3) ^ ((d : ℝ) / 2)
  let P := 1 / (4 * d : ℝ)
  let E := ε ^ (1 / 4 : ℝ)
  let b := min (X / (4 * Cᵦ)) E
  let R := max (2 * K + 2) (max (1 + 32 / ε) (6 * (cRad d * cAttach d) + 2))
  have hX : 0 < X := by dsimp [X]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hb : 0 < b := lt_min (div_pos hX (mul_pos (by norm_num) hCᵦ)) hE
  have hD : 0 < (4 * d : ℝ) := by positivity
  let rStar := max R ((b⁻¹) ^ (4 : ℝ))
  let vStar := b ^ P⁻¹
  have hrStar : 0 < rStar := (Real.rpow_pos_of_pos (inv_pos.mpr hb) _).trans_le (le_max_right _ _)
  have hvStar : 0 < vStar := Real.rpow_pos_of_pos hb _
  refine ⟨b, rStar, vStar, hb, hrStar, hvStar, le_max_left _ _, ?_⟩
  intro cEff ρ v hc hρ hv hv'
  have hρpos := hrStar.trans_le hρ
  have hρ' : ρ⁻¹ ^ (1 / 4 : ℝ) ≤ b := by
    rw [Real.inv_rpow hρpos.le, ← Real.rpow_neg hρpos.le, show (-(1 / 4) : ℝ) = -(4 : ℝ)⁻¹ by norm_num]
    have he : ((b⁻¹) ^ (4 : ℝ)) ^ (-(4 : ℝ)⁻¹) = b := by
      rw [Real.rpow_neg (Real.rpow_nonneg (inv_nonneg.mpr hb.le) _),
        Real.rpow_rpow_inv (inv_nonneg.mpr hb.le) (by norm_num), inv_inv]
    rw [← he]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (inv_pos.mpr hb) _)
      ((le_max_right _ _).trans hρ) (by norm_num)
  have hvb : v ^ P ≤ b := by
    have hP := div_pos zero_lt_one hD
    exact (Real.rpow_le_rpow hv hv' hP.le).trans_eq (Real.rpow_inv_rpow hb.le hP.ne')
  have hq : Cᵦ * b ≤ X / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hCᵦ.le).trans_eq ?_
    field_simp [hCᵦ.ne']
  have hsum : cEff + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ P ≤ 3 * b := by
    linarith only [hc, hρ', hvb]
  have hsumE : cEff + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ P ≤ 3 * E :=
    hsum.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  constructor
  · have h := mul_le_mul_of_nonneg_left hsum hCᵦ.le
    rw [mul_add, mul_add] at h
    have hlarge' : Cᵦ * K ^ (-1 / 4 : ℝ) ≤ X / 4 := hlarge.trans_eq (by dsimp [X]; ring)
    have h₃ : Cᵦ * (3 * b) = 3 * (Cᵦ * b) := by ring
    rw [h₃] at h
    calc
      _ = Cᵦ * K ^ (-1 / 4 : ℝ) +
          (Cᵦ * cEff + Cᵦ * ρ⁻¹ ^ (1 / 4 : ℝ) + Cᵦ * v ^ P) := by ring
      _ ≤ X := by linarith only [hlarge', h, hq]
  · have h := mul_le_mul_of_nonneg_left hsumE hCᵦ.le
    calc
      _ = Cᵦ * (cEff + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ P) + Cᵦ * E := by ring
      _ ≤ _ := by
        have h₃ : Cᵦ * (3 * E) + Cᵦ * E = 4 * Cᵦ * E := by ring
        exact (add_le_add_left h _).trans_eq h₃

/-- The printed generation-gap threshold (Section 8) implies
both scale-invariant gap inequalities used at Section 8. -/
theorem gradient_gap_bounds {ε K r g : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hK : 1 ≤ K) (hr : 0 < r)
    (hg : g ≤ (1 / 50 : ℝ) ^ 2 * ε ^ 2 / (6400 * K)) :
    let t₀ := (1 / 50 : ℝ) * ε * r / 64
    let u₀ := t₀ / 10
    g * (500 * r) ≤ u₀ / K ∧ g * (1200 * r) ≤ ε * t₀ := by
  dsimp only
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  constructor
  · refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans ?_
    apply (mul_le_mul_iff_of_pos_right hK₀).mp
    field_simp [hK₀.ne']
    linarith only [hε₁]
  · refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans ?_
    apply (mul_le_mul_iff_of_pos_right hK₀).mp
    field_simp [hK₀.ne']
    linarith only [hK]

end IsotropicDrift.Foundations.GradientCore

end
