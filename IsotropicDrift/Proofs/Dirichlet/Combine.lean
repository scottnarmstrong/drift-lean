/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The final combination of the three error terms

The paper, Section 15: the sum of the trace, flattening,
duality, drift and density terms is bounded by `VV R θ (a₀ + R A₂ + R^{1+s} H)`.
-/

public section

namespace IsotropicDrift.Proofs.Dirichlet

/-- Combination of the bounds of the comparison argument. -/
theorem combine_real {N Dr M R VV a0 aF A2 Hr Cas Cad Cd T1 Y kt μL μs Rp Sf : ℝ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hVV : 0 < VV) (ha0 : 0 ≤ a0) (haF : 0 ≤ aF) (hA2 : 0 ≤ A2)
    (hHr : 0 ≤ Hr) (hCas : 0 ≤ Cas) (hCad : 0 ≤ Cad) (hT1 : 0 ≤ T1)
    (hY : 0 ≤ Y) (hkt : 0 ≤ kt) (hμL : 0 ≤ μL) (hμs : 0 ≤ μs) (hRp : 0 ≤ Rp)
    (haF2 : aF ≤ 2 * A2)
    (hN : N ≤ Dr + Cas * M ^ 3 * VV * R * (a0 + R * aF) * T1)
    (hDr : Dr ≤ Cad * M ^ 4 * VV * R * ((a0 + R * aF) * Y + a0 * kt) + Cd * M * R * Sf)
    (hSf : Cd * M * R * Sf ≤ Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr))) :
    N ≤ VV * R * (M ^ 4 * (2 * Cas * T1 + 2 * Cad * Y + Cad * kt + Cd ^ 2 * μL + Cd ^ 2 * μs)) *
      (a0 + R * A2 + Rp * R * Hr) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hM3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hM2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  set X := a0 with hX
  set Z := R * A2 with hZ
  set W := Rp * R * Hr with hW
  have hX0 : 0 ≤ X := ha0
  have hZ0 : 0 ≤ Z := mul_nonneg hR0 hA2
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hRp hR0) hHr
  have hRaF : R * aF ≤ 2 * Z := by
    calc R * aF ≤ R * (2 * A2) := mul_le_mul_of_nonneg_left haF2 hR0
      _ = 2 * Z := by rw [hZ]; ring
  have hXaF : X + R * aF ≤ 2 * (X + Z) := by linarith only [hRaF, hX0]
  have hVR : 0 ≤ VV * R := mul_nonneg hVV.le hR0
  have hP : 0 ≤ X + Z + W := by linarith only [hX0, hZ0, hW0]
  -- the pieces
  have h1 : Cas * M ^ 3 * VV * R * (X + R * aF) * T1 ≤
      VV * R * (M ^ 4 * (2 * Cas * T1)) * (X + Z + W) := by
    have e1 : Cas * M ^ 3 * (X + R * aF) * T1 ≤ M ^ 4 * (2 * Cas * T1) * (X + Z + W) := by
      have a1 : (X + R * aF) ≤ 2 * (X + Z + W) := by linarith only [hXaF, hW0, hZ0, hX0]
      calc Cas * M ^ 3 * (X + R * aF) * T1
          ≤ Cas * M ^ 4 * (2 * (X + Z + W)) * T1 := by
            apply mul_le_mul_of_nonneg_right _ hT1
            apply mul_le_mul _ a1 (by have := mul_nonneg hR0 haF; linarith only [hX0, this])
              (by positivity)
            exact mul_le_mul_of_nonneg_left hM3 hCas
        _ = M ^ 4 * (2 * Cas * T1) * (X + Z + W) := by ring
    calc Cas * M ^ 3 * VV * R * (X + R * aF) * T1
        = VV * R * (Cas * M ^ 3 * (X + R * aF) * T1) := by ring
      _ ≤ VV * R * (M ^ 4 * (2 * Cas * T1) * (X + Z + W)) := mul_le_mul_of_nonneg_left e1 hVR
      _ = _ := by ring
  have h2 : Cad * M ^ 4 * VV * R * ((X + R * aF) * Y) ≤
      VV * R * (M ^ 4 * (2 * Cad * Y)) * (X + Z + W) := by
    have a1 : (X + R * aF) ≤ 2 * (X + Z + W) := by linarith only [hXaF, hW0, hZ0, hX0]
    calc Cad * M ^ 4 * VV * R * ((X + R * aF) * Y)
        = VV * R * (Cad * M ^ 4 * ((X + R * aF) * Y)) := by ring
      _ ≤ VV * R * (Cad * M ^ 4 * ((2 * (X + Z + W)) * Y)) := by
          apply mul_le_mul_of_nonneg_left _ hVR
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right a1 hY
      _ = _ := by ring
  have h3 : Cad * M ^ 4 * VV * R * (X * kt) ≤
      VV * R * (M ^ 4 * (Cad * kt)) * (X + Z + W) := by
    have : X ≤ X + Z + W := by linarith only [hZ0, hW0]
    calc Cad * M ^ 4 * VV * R * (X * kt)
        = VV * R * (M ^ 4 * (Cad * kt)) * X := by ring
      _ ≤ VV * R * (M ^ 4 * (Cad * kt)) * (X + Z + W) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr)) ≤
      VV * R * (M ^ 4 * (Cd ^ 2 * μL + Cd ^ 2 * μs)) * (X + Z + W) := by
    have e : Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr)) =
        VV * R * (Cd ^ 2 * M ^ 2) * (μL * Z + μs * W) := by
      rw [hZ, hW]; ring
    rw [e]
    have a1 : μL * Z + μs * W ≤ (μL + μs) * (X + Z + W) := by
      nlinarith only [mul_nonneg hμL hX0, mul_nonneg hμL hW0, mul_nonneg hμs hX0,
        mul_nonneg hμs hZ0]
    calc VV * R * (Cd ^ 2 * M ^ 2) * (μL * Z + μs * W)
        ≤ VV * R * (Cd ^ 2 * M ^ 4) * ((μL + μs) * (X + Z + W)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2 (by positivity))
            hVR) a1 (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := hN.trans (add_le_add hDr le_rfl)
  have hexp : Cad * M ^ 4 * VV * R * ((X + R * aF) * Y + X * kt) =
      Cad * M ^ 4 * VV * R * ((X + R * aF) * Y) + Cad * M ^ 4 * VV * R * (X * kt) := by ring
  rw [hexp] at hsum
  calc N ≤ _ := hsum
    _ ≤ VV * R * (M ^ 4 * (2 * Cas * T1)) * (X + Z + W) +
        VV * R * (M ^ 4 * (2 * Cad * Y)) * (X + Z + W) +
        VV * R * (M ^ 4 * (Cad * kt)) * (X + Z + W) +
        VV * R * (M ^ 4 * (Cd ^ 2 * μL + Cd ^ 2 * μs)) * (X + Z + W) := by
        linarith only [h1, h2, h3, h4, hSf]
    _ = _ := by ring

/-- `combine_real` with the multiplier replaced by a larger one. -/
theorem combine_final {N Dr M R VV a0 aF A2 Hr Cas Cad Cd T1 Y kt μL μs Rp Sf Θ : ℝ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hVV : 0 < VV) (ha0 : 0 ≤ a0) (haF : 0 ≤ aF) (hA2 : 0 ≤ A2)
    (hHr : 0 ≤ Hr) (hCas : 0 ≤ Cas) (hCad : 0 ≤ Cad) (hT1 : 0 ≤ T1)
    (hY : 0 ≤ Y) (hkt : 0 ≤ kt) (hμL : 0 ≤ μL) (hμs : 0 ≤ μs) (hRp : 0 ≤ Rp)
    (haF2 : aF ≤ 2 * A2)
    (hN : N ≤ Dr + Cas * M ^ 3 * VV * R * (a0 + R * aF) * T1)
    (hDr : Dr ≤ Cad * M ^ 4 * VV * R * ((a0 + R * aF) * Y + a0 * kt) + Cd * M * R * Sf)
    (hSf : Cd * M * R * Sf ≤ Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr)))
    (hΘ : M ^ 4 * (2 * Cas * T1 + 2 * Cad * Y + Cad * kt + Cd ^ 2 * μL + Cd ^ 2 * μs) ≤ Θ) :
    N ≤ VV * R * Θ * (a0 + R * A2 + Rp * R * Hr) := by
  have h := combine_real hM hR hVV ha0 haF hA2 hHr hCas hCad hT1 hY hkt hμL hμs hRp haF2 hN hDr hSf
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ
    (mul_nonneg hVV.le (zero_le_one.trans hR))) ?_)
  have : 0 ≤ R * A2 := mul_nonneg (zero_le_one.trans hR) hA2
  have : 0 ≤ Rp * R * Hr := mul_nonneg (mul_nonneg hRp (zero_le_one.trans hR)) hHr
  nlinarith only [ha0, this, ‹0 ≤ R * A2›]

/-- The density source term in terms of the normalized norms. -/
theorem source_term_bound {Sf Cd M R VV A2 Hr μL μs Rp : ℝ} (hVV : 0 ≤ VV) (hA2 : 0 ≤ A2) (hHr : 0 ≤ Hr) (hμL : 0 ≤ μL) (hμs : 0 ≤ μs)
    (hRp : 0 ≤ Rp)
    (hSf : Sf = 0 ∨ Sf = Cd * M * R * (μL * (VV * A2) + μs * (Rp * Hr) * VV)) :
    Cd * M * R * Sf ≤ Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr)) := by
  have hnn : 0 ≤ Cd ^ 2 * M ^ 2 * R ^ 2 * VV * (μL * A2 + μs * (Rp * Hr)) := by positivity
  rcases hSf with h | h
  · rw [h, mul_zero]; exact hnn
  · rw [h]; apply le_of_eq; ring

end IsotropicDrift.Proofs.Dirichlet
