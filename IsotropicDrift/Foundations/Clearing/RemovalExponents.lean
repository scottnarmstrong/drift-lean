/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The two exponent triples in clearing -/

public section

namespace IsotropicDrift.Foundations.Clearing

/-- The exponent relations used in Section 8.
The fourth exponent is the printed choice `16*d`; the last witness is
defined by its reciprocal. -/
theorem removal_exponent_relations {d : ℕ} (hd : 3 ≤ d) {s t q : ℝ}
    (hex : (s = 2 * d ∧ t = 4 * d ∧ q = 8 * d) ∨
      (s = 3 ∧ t = 12 * d / (4 * d - 3) ∧ q = 6 * d / (2 * d - 3))) :
    2 ≤ s ∧ s < t ∧ 4 / 3 ≤ t ∧ t ≤ q ∧ 1 < 16 * (d : ℝ) ∧
      (d : ℝ) * (1 / s - 1 / t) = 1 / 4 ∧
      ∃ a : ℝ, 1 ≤ a ∧ q.HolderTriple a (Real.conjExponent (16 * d)) ∧ a < Real.conjExponent t := by
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := (by norm_num : (0 : ℝ) < 3).trans_le hd₃
  have hd₂ : 0 < 2 * (d : ℝ) - 3 := by linarith only [hd₃]
  have hd₄ : 0 < 4 * (d : ℝ) - 3 := by linarith only [hd₃]
  have hb : 1 < 16 * (d : ℝ) := by linarith only [hd₃]
  have hrel : 2 ≤ s ∧ s < t ∧ 4 / 3 ≤ t ∧ t ≤ q ∧
      (d : ℝ) * (1 / s - 1 / t) = 1 / 4 ∧ q⁻¹ + (16 * (d : ℝ))⁻¹ < t⁻¹ := by
    rcases hex with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by linarith only [hd₃], by linarith only [hd₀], by linarith only [hd₃],
        by linarith only [hd₀], ?_, ?_⟩
      · field_simp [hd₀.ne']; ring
      · have he : (8 * (d : ℝ))⁻¹ + (16 * (d : ℝ))⁻¹ = 3 / (16 * (d : ℝ)) := by
          field_simp [hd₀.ne']; ring
        rw [he, ← one_div (4 * (d : ℝ))]
        have h : 1 / (4 * (d : ℝ)) = 4 / (16 * (d : ℝ)) := by
          field_simp [hd₀.ne']; ring
        rw [h]
        exact div_lt_div_of_pos_right (by norm_num) (mul_pos (by norm_num) hd₀)
    · have hst : (3 : ℝ) < 12 * d / (4 * d - 3) :=
        (lt_div_iff₀ hd₄).mpr (by ring_nf; norm_num)
      have he : (12 * (d : ℝ) / (4 * d - 3))⁻¹ -
          (6 * (d : ℝ) / (2 * d - 3))⁻¹ = 1 / (4 * d) := by
        field_simp [hd₀.ne', hd₂.ne', hd₄.ne']; ring
      have hq₀ : 0 < 6 * (d : ℝ) / (2 * d - 3) := div_pos (by positivity) hd₂
      have ht₀ : 0 < 12 * (d : ℝ) / (4 * d - 3) := div_pos (by positivity) hd₄
      have hgap : (16 * (d : ℝ))⁻¹ < 1 / (4 * (d : ℝ)) := by
        rw [← one_div (16 * (d : ℝ))]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hd₀])
      have htq : 12 * (d : ℝ) / (4 * d - 3) ≤ 6 * (d : ℝ) / (2 * d - 3) := by
        apply (inv_le_inv₀ hq₀ ht₀).mp
        have h : 0 < 1 / (4 * (d : ℝ)) := by positivity
        linarith only [he, h]
      refine ⟨by norm_num, hst, (by norm_num : (4 / 3 : ℝ) ≤ 3).trans hst.le, htq, ?_,
        by linarith only [he, hgap]⟩
      field_simp [hd₀.ne', hd₄.ne']; ring
  rcases hrel with ⟨hs, hst, ht, htq, hscale, hinv⟩
  have ht₁ : 1 < t := ((by norm_num : (1 : ℝ) < 2).trans_le hs).trans hst
  have hb₀ : 0 < 16 * (d : ℝ) := zero_lt_one.trans hb
  have hq₀ : 0 < q := (zero_lt_one.trans ht₁).trans_le htq
  have hδ₀ : 0 < q⁻¹ + (16 * (d : ℝ))⁻¹ := add_pos (inv_pos.mpr hq₀) (inv_pos.mpr hb₀)
  let u := (q⁻¹ + (16 * (d : ℝ))⁻¹)⁻¹
  have htU : t < u := (lt_inv_comm₀ (zero_lt_one.trans ht₁) hδ₀).mpr hinv
  have hu₁ : 1 < u := ht₁.trans htU
  have huc := Real.HolderConjugate.conjExponent hu₁
  have htc := Real.HolderConjugate.conjExponent ht₁
  have hbc := Real.HolderConjugate.conjExponent hb
  have hU : u⁻¹ = q⁻¹ + (16 * (d : ℝ))⁻¹ := inv_inv _
  refine ⟨hs, hst, ht, htq, hb, hscale, Real.conjExponent u, huc.symm.lt.le,
    ⟨?_, hq₀, huc.symm.pos⟩, ?_⟩
  · linarith only [hU, huc.inv_add_inv_eq_one, hbc.inv_add_inv_eq_one]
  · apply (inv_lt_inv₀ htc.symm.pos huc.symm.pos).mp
    linarith only [hU, hinv, huc.inv_add_inv_eq_one, htc.inv_add_inv_eq_one]

end IsotropicDrift.Foundations.Clearing
