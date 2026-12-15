/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the drift into the energy

The paper, Section 15. The scalar inequality
`A² ≤ 6AY + CMϑ(A+E)(A+Y) + ΣA` with `CMϑ ≤ 1/4` gives `A ≤ C(Y + CMϑ E + Σ)`.
-/

public section

namespace IsotropicDrift.Foundations.DirichletDrift

/-- Absorption of the small drift term (Section 15). -/
theorem absorb_drift {A Y V S ε : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (h : A ^ 2 ≤ 6 * A * Y + ε * (A + V) * (A + 2 * Y) + S * A) :
    A ≤ 12 * (Y + ε * V + S) := by
  by_contra hcon0
  have hcon := not_le.mp hcon0
  have hT : 0 ≤ Y + ε * V + S := by positivity
  have hεV : 0 ≤ ε * V := mul_nonneg hε hV
  have h1 : ε * A * A ≤ A * A / 4 := by nlinarith only [hε', mul_nonneg hA hA]
  have h2 : ε * A * (2 * Y) ≤ A * Y / 2 := by
    nlinarith only [hε', mul_nonneg hA hY]
  have h3 : ε * V * (A + 2 * Y) = A * (ε * V) + 2 * Y * (ε * V) := by ring
  have h4 : Y * (ε * V) ≤ (Y + ε * V + S) * (Y + ε * V + S) / 4 := by
    nlinarith only [sq_nonneg (Y - ε * V), hY, hεV, hS, mul_nonneg hY hS, mul_nonneg hεV hS,
      mul_nonneg hS hS]
  have h5 : A * Y ≤ A * (Y + ε * V + S) := by nlinarith only [hA, hεV, hS]
  have h6 : A * (ε * V) ≤ A * (Y + ε * V + S) := by nlinarith only [hA, hY, hS]
  have h7 : S * A ≤ A * (Y + ε * V + S) := by nlinarith only [hA, hY, hεV]
  set T := Y + ε * V + S with hTdef
  have h8 : A ^ 2 ≤ 6 * A * Y + (ε * A * A + ε * A * (2 * Y) + ε * V * (A + 2 * Y)) + S * A := by
    calc A ^ 2 ≤ _ := h
      _ = _ := by ring
  have h9 : 12 * T < A := hcon
  have h10 : T * T ≤ A * T / 12 := by nlinarith only [h9, hT]
  nlinarith only [h8, h1, h2, h3, h4, h5, h6, h7, h10, h9, hT, hA]

/-- The Sobolev bound on the test function turns the drift term into `ε(A+V)(A+2Y)`
with `ε = Cs M (√R T)`, which is absorbed when `M (√R T) ≤ 1/(4(Cs+1))`. -/
theorem absorb_of_sobolev {A Y W T V I Sg Cs M R : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y) (hV : 0 ≤ V)
    (hT : 0 ≤ T) (hSg : 0 ≤ Sg) (hCs : 0 ≤ Cs) (hM : 0 ≤ M)
    (hcd : M * (Real.sqrt R * T) ≤ 1 / (4 * (Cs + 1)))
    (hI : A ^ 2 ≤ 6 * A * Y + T * (A + V) * W + I)
    (hW : W ≤ Cs * M * Real.sqrt R * (A + 2 * Y)) (hIle : I ≤ Sg * A) :
    A ≤ 12 * (Y + Cs * M * (Real.sqrt R * T) * V + Sg) := by
  have hε₀ : 0 ≤ Cs * M * (Real.sqrt R * T) := by positivity
  have hε : Cs * M * (Real.sqrt R * T) ≤ 1 / 4 := by
    have h1 : Cs * (M * (Real.sqrt R * T)) ≤ Cs * (1 / (4 * (Cs + 1))) :=
      mul_le_mul_of_nonneg_left hcd hCs
    have h2 : Cs * (1 / (4 * (Cs + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hCs]
    linarith only [h1, h2, mul_assoc Cs M (Real.sqrt R * T)]
  have hTW : T * (A + V) * W ≤ Cs * M * (Real.sqrt R * T) * (A + V) * (A + 2 * Y) := by
    have h := mul_le_mul_of_nonneg_left hW (mul_nonneg hT (add_nonneg hA hV))
    calc _ ≤ _ := h
      _ = _ := by ring
  exact absorb_drift hA hY hV hSg hε₀ hε (by linarith only [hI, hTW, hIle])

/-- Assembly of the final bound from the energy bound `A ≤ 12(Y + εV + Sg)`, the Sobolev
bound for `‖ψ z‖`, and the cover bounds for `Y` and `‖(1-ψ) z‖`. -/
theorem assemble_drift {A Y Wn Zt Vv Sg Cs M R Γ Y₀ Θ C₀ K E Z ϑ : ℝ} (hV : 0 ≤ Vv) (hSg : 0 ≤ Sg) (hCs : 0 ≤ Cs) (hM : 1 ≤ M) (hR : 0 < R) (hΓ : 0 ≤ Γ)
    (hE : 0 ≤ E) (hϑ : 0 ≤ ϑ) (hK : 0 ≤ K) (hY₀ : Y₀ = K * E)
    (hAle : A ≤ 12 * (Y + Cs * M * ϑ * Vv + Sg))
    (hWn : Wn ≤ Cs * M * R * (A + 2 * Y)) (hZ : Z ≤ Wn + Zt)
    (hZt : Zt ≤ 2 * Γ * Θ) (hΘ : Θ ≤ R * Y₀) (hYle : Y ≤ 2 * Γ * Y₀)
    (hC₀ : 12 * Cs ^ 2 + 12 * Cs + (28 * Cs + 2) * K ≤ C₀) :
    Z ≤ C₀ * M ^ 2 * R * ϑ * Vv + C₀ * M * R * Sg + C₀ * M * R * E * Γ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hY₀0 : 0 ≤ Y₀ := by rw [hY₀]; positivity
  have hCR : 0 ≤ Cs * M * R := by positivity
  have h1 : Wn ≤ Cs * M * R * (14 * Y + 12 * (Cs * M * ϑ * Vv + Sg)) := by
    refine hWn.trans (mul_le_mul_of_nonneg_left ?_ hCR)
    linarith only [hAle]
  have h2 : Cs * M * R * (14 * Y) ≤ Cs * M * R * (28 * Γ * Y₀) :=
    mul_le_mul_of_nonneg_left (by linarith only [hYle]) hCR
  have h3 : Zt ≤ 2 * Γ * (R * Y₀) := hZt.trans (mul_le_mul_of_nonneg_left hΘ (by positivity))
  have h4 : 2 * Γ * (R * Y₀) ≤ 2 * (M * R) * (Γ * Y₀) := by
    have : R ≤ M * R := le_mul_of_one_le_left hR.le hM
    nlinarith only [mul_nonneg hΓ hY₀0, this, hΓ, hY₀0, mul_nonneg (mul_nonneg hΓ hY₀0) (sub_nonneg.mpr this)]
  have hT1 : 0 ≤ M ^ 2 * R * ϑ * Vv := by positivity
  have hT2 : 0 ≤ M * R * Sg := by positivity
  have hT3 : 0 ≤ M * R * E * Γ := by positivity
  have hc1 : 12 * Cs ^ 2 ≤ C₀ := by nlinarith only [hC₀, hCs, hK, mul_nonneg hCs hCs, mul_nonneg hCs hK]
  have hc2 : 12 * Cs ≤ C₀ := by nlinarith only [hC₀, hCs, hK, mul_nonneg hCs hCs, mul_nonneg hCs hK]
  have hc3 : (28 * Cs + 2) * K ≤ C₀ := by nlinarith only [hC₀, hCs, hK, mul_nonneg hCs hCs]
  have e1 : Z ≤ 12 * Cs ^ 2 * (M ^ 2 * R * ϑ * Vv) + 12 * Cs * (M * R * Sg) +
      (28 * Cs + 2) * K * (M * R * E * Γ) := by
    have e : Cs * M * R * (28 * Γ * Y₀) + 2 * (M * R) * (Γ * Y₀) =
        (28 * Cs + 2) * K * (M * R * E * Γ) := by rw [hY₀]; ring
    have e' : Cs * M * R * (14 * Y + 12 * (Cs * M * ϑ * Vv + Sg)) =
        Cs * M * R * (14 * Y) + 12 * Cs ^ 2 * (M ^ 2 * R * ϑ * Vv) + 12 * Cs * (M * R * Sg) := by
      ring
    linarith only [hZ, h1, h2, h3, h4, e, e']
  have f1 := mul_le_mul_of_nonneg_right hc1 hT1
  have f2 := mul_le_mul_of_nonneg_right hc2 hT2
  have f3 := mul_le_mul_of_nonneg_right hc3 hT3
  have g : C₀ * M ^ 2 * R * ϑ * Vv + C₀ * M * R * Sg + C₀ * M * R * E * Γ =
      C₀ * (M ^ 2 * R * ϑ * Vv) + C₀ * (M * R * Sg) + C₀ * (M * R * E * Γ) := by ring
  linarith only [e1, f1, f2, f3, g]

/-- The Hölder-source bound `|∫ q f z| ≤ CH(Rμ‖f‖‖∇z‖ + 6 μ^s 𝓕 √|U| ‖z‖)` with
`‖∇z‖ ≤ L A` and `‖z‖ ≤ Cs M R A` gives `Σ_f A`. -/
theorem source_algebra {CH Cs M R μ L Fn G A Gz Zz Sg : ℝ} (hCH : 0 ≤ CH) (hCs : 0 ≤ Cs)
    (hM : 1 ≤ M) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hFn : 0 ≤ Fn) (hG : 0 ≤ G)
    (hA : 0 ≤ A) (hGz : Gz ≤ L * A) (hZz : Zz ≤ Cs * M * R * A)
    (hSg : CH * (1 + 6 * Cs) * M * R * (μ * L * Fn + G) ≤ Sg) :
    CH * (R * μ * Fn * Gz + (1 + 5) * G * Zz) ≤ Sg * A := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h1 : R * μ * Fn * Gz ≤ R * μ * Fn * (L * A) :=
    mul_le_mul_of_nonneg_left hGz (by positivity)
  have h2 : (1 + 5) * G * Zz ≤ (1 + 5) * G * (Cs * M * R * A) :=
    mul_le_mul_of_nonneg_left hZz (by positivity)
  have h3 : CH * (R * μ * Fn * Gz + (1 + 5) * G * Zz) ≤
      CH * (R * μ * Fn * (L * A) + (1 + 5) * G * (Cs * M * R * A)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCH
  have h4 : CH * (R * μ * Fn * (L * A) + (1 + 5) * G * (Cs * M * R * A)) ≤
      CH * (1 + 6 * Cs) * M * R * (μ * L * Fn + G) * A := by
    have e : CH * (1 + 6 * Cs) * M * R * (μ * L * Fn + G) * A -
        CH * (R * μ * Fn * (L * A) + (1 + 5) * G * (Cs * M * R * A)) =
        CH * R * A * (((1 + 6 * Cs) * M - 1) * (μ * L * Fn) + G * M) := by ring
    have : 0 ≤ CH * R * A * (((1 + 6 * Cs) * M - 1) * (μ * L * Fn) + G * M) := by
      have h6 : 0 ≤ (1 + 6 * Cs) * M - 1 := by nlinarith only [hM, hCs, mul_nonneg hCs hM0]
      have : 0 ≤ ((1 + 6 * Cs) * M - 1) * (μ * L * Fn) + G * M :=
        add_nonneg (mul_nonneg h6 (by positivity)) (by positivity)
      positivity
    linarith only [e, this]
  have h5 : CH * (1 + 6 * Cs) * M * R * (μ * L * Fn + G) * A ≤ Sg * A :=
    mul_le_mul_of_nonneg_right hSg hA
  linarith only [h3, h4, h5]

end IsotropicDrift.Foundations.DirichletDrift
