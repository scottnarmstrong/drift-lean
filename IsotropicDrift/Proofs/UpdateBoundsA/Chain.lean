/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The generation recursion of the nonlinear step (Section 11)

At a fixed point the nonlinear step of `d.update` multiplies the current pair by one factor
`m_g` and adds one skew term `Q_g` per generation: `χ_{g+1} = m_g χ_g`,
`J_{g+1} = m_g J_g + Q_g`, where `χ_g = ρ_g/ρ_n` and `J_g = h_g - χ_g h_n`. If `|m_g - 1| ≤ e` and
`|Q_g| ≤ e'`, the pair stays within `u + 2 g e` and `(1 + 2 g e)(U + g e')` of the linear one
(the two printed bounds of Section 11 are the cases `g ≤ n - 8`).
-/

public section

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- `(1 + e)^g ≤ 1 + 2 g e` when `2 g e ≤ 1`. -/
theorem one_add_pow_le {e : ℝ} (he : 0 ≤ e) (g : ℕ) (h : 2 * g * e ≤ 1) :
    (1 + e) ^ g ≤ 1 + 2 * g * e := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h' : 2 * (g : ℝ) * e ≤ 1 := by
      have : (g : ℝ) ≤ (g + 1 : ℕ) := by push_cast; linarith only
      nlinarith only [h, this, he]
    have := ih h'
    calc (1 + e) ^ (g + 1) = (1 + e) ^ g * (1 + e) := pow_succ _ _
      _ ≤ (1 + 2 * g * e) * (1 + e) :=
        mul_le_mul_of_nonneg_right this (by linarith only [he])
      _ ≤ 1 + 2 * ((g + 1 : ℕ) : ℝ) * e := by
        push_cast at h ⊢
        nlinarith only [h, he, mul_nonneg he he]

/-- The scalar recursion: `χ_{g+1} = m_g χ_g`. -/
theorem chain_chi {χ m : ℕ → ℝ} {u e : ℝ} {G : ℕ} (he : 0 ≤ e)
    (hG : u + 2 * G * e ≤ 1 / 2) (h0 : |χ 0 - 1| ≤ u)
    (hm : ∀ g < G, |m g - 1| ≤ e) (hχ : ∀ g < G, χ (g + 1) = m g * χ g) :
    ∀ g ≤ G, |χ g - 1| ≤ u + 2 * g * e := by
  intro g
  induction g with
  | zero => intro _; simpa using h0
  | succ g ih =>
    intro hg
    have hgG : g < G := hg
    have ihg := ih hgG.le
    have hgR : (g : ℝ) ≤ G := by exact_mod_cast hgG.le
    have hb : u + 2 * g * e ≤ 1 / 2 := by nlinarith only [hG, hgR, he]
    have hχg : |χ g| ≤ 3 / 2 := by
      have := abs_sub_abs_le_abs_sub (χ g) 1
      rw [abs_one] at this
      linarith only [this, ihg, hb]
    have hmg := hm g hgG
    have key : χ (g + 1) - 1 = (m g - 1) * χ g + (χ g - 1) := by
      rw [hχ g hgG]; ring
    rw [key]
    calc |(m g - 1) * χ g + (χ g - 1)| ≤ |(m g - 1) * χ g| + |χ g - 1| := abs_add_le _ _
      _ = |m g - 1| * |χ g| + |χ g - 1| := by rw [abs_mul]
      _ ≤ e * (3 / 2) + (u + 2 * g * e) := by
        gcongr
      _ ≤ u + 2 * ((g + 1 : ℕ) : ℝ) * e := by push_cast; nlinarith only [he]

/-- The matrix recursion: `J_{g+1} = m_g J_g + Q_g`. -/
theorem chain_J {J Q : ℕ → Mat d} {m : ℕ → ℝ} {U e e' : ℝ} {G : ℕ} (hU : 0 ≤ U) (he : 0 ≤ e)
    (he' : 0 ≤ e') (hG : 2 * G * e ≤ 1) (h0 : OpNormLe (J 0) U)
    (hm : ∀ g < G, |m g - 1| ≤ e) (hQ : ∀ g < G, OpNormLe (Q g) e')
    (hJ : ∀ g < G, J (g + 1) = m g • J g + Q g) :
    ∀ g ≤ G, OpNormLe (J g) ((1 + 2 * g * e) * (U + g * e')) := by
  intro g
  induction g with
  | zero => intro _; simpa using h0
  | succ g ih =>
    intro hg
    have hgG : g < G := hg
    have ihg := ih hgG.le
    have hgR : (g : ℝ) ≤ G := by exact_mod_cast hgG.le
    have hg1 : 2 * (g : ℝ) * e ≤ 1 := by nlinarith only [hG, hgR, he]
    have hm1 : |m g| ≤ 1 + e := by
      have := abs_sub_abs_le_abs_sub (m g) 1
      rw [abs_one] at this
      linarith only [this, hm g hgG]
    have hA := (ihg.smul (m g)).add (hQ g hgG)
    rw [← hJ g hgG] at hA
    refine hA.mono ?_
    have hne : 0 ≤ (1 + 2 * (g : ℝ) * e) * (U + g * e') := by positivity
    have h1 : |m g| * ((1 + 2 * (g : ℝ) * e) * (U + g * e')) ≤
        (1 + 2 * (g + 1 : ℝ) * e) * (U + g * e') := by
      have h2 : |m g| * (1 + 2 * (g : ℝ) * e) ≤ 1 + 2 * (g + 1 : ℝ) * e := by
        nlinarith only [hm1, hg1, he, abs_nonneg (m g), mul_nonneg he (by positivity : (0 : ℝ) ≤ g)]
      calc _ = (|m g| * (1 + 2 * (g : ℝ) * e)) * (U + g * e') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    push_cast
    nlinarith only [h1, he, he', hg1, hU, mul_nonneg he (by positivity : (0 : ℝ) ≤ g)]

end IsotropicDrift.Construction

end
