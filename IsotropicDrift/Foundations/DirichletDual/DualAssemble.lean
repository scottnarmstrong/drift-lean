/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Collecting the bounds of the duality step

The paper, Section 15. Pure real arithmetic: the grid
comparison, the retained-cube bound, the current bound and the strip bound combine into the
single estimate `C M² R 𝖣 (ε^{1/2} + (l/R)^{1/2} + k^{1/2} R^{-τ/8})`.
-/

public section

namespace IsotropicDrift.Foundations.DirichletDual

/-- The constant of the assembly. -/
def dualAssembleConst (Cg C₁ Cb : ℝ) : ℝ :=
  Cg * ((C₁ + 4) + (7 * C₁ + 5) * (1 + Cb) + (C₁ + 1))

theorem dualAssembleConst_nonneg {Cg C₁ Cb : ℝ} (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb) :
    0 ≤ dualAssembleConst Cg C₁ Cb := by
  unfold dualAssembleConst
  positivity

theorem dual_assemble {Cg C₁ Cb M R l s e D Gn Fn A uS Hf Q P Ms W b N0 θ D₀ Src k' t κC : ℝ}
    (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb) (hM : 1 ≤ M) (hR : 0 < R)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hls : l ≤ s * R) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hFn : 0 ≤ Fn) (hk' : 0 ≤ k') (ht : 0 ≤ t) (hD₀0 : 0 ≤ D₀)
    (hMain : N0 ≤ Cg * (R * Ms + (R * s + b) * P + R * s * W))
    (hMs : Ms ≤ M * ((e + θ) * D₀ + Src * Fn)) (hSrc : Src ≤ 2 * l) (hθ : θ ≤ s)
    (hD₀ : D₀ ≤ A + Gn + uS * Fn) (hA : A ≤ C₁ * M * D) (hGn : Gn ≤ D) (hRF : R * Fn ≤ D)
    (huS : uS ≤ R) (hHf : Hf ≤ C₁ * M ^ 2 * D) (hQ : Q ≤ 5 * κC * (A + uS * Fn))
    (hκ : κC ≤ M) (hA0 : 0 ≤ A) (huS0 : 0 ≤ uS) (hP : P ≤ Q + 2 * Hf)
    (hW : W ≤ Hf + l * Fn) (hb : b ≤ Cb * (k' * R * t)) (hP0 : 0 ≤ P) :
    N0 ≤ dualAssembleConst Cg C₁ Cb * M ^ 2 * R * D * (e + s + k' * t) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMM : M ≤ M ^ 2 := by nlinarith only [hM]
  have hZ : 0 ≤ M ^ 2 * D := by positivity
  have hMD : M * D ≤ M ^ 2 * D := mul_le_mul_of_nonneg_right hMM hD
  have hDM : D ≤ M * D := le_mul_of_one_le_left hD hM
  have hDZ : D ≤ M ^ 2 * D := hDM.trans hMD
  have hRFs : R * Fn ≥ 0 := by positivity
  -- the source term
  have hlF : l * Fn ≤ s * D := by
    calc l * Fn ≤ (s * R) * Fn := mul_le_mul_of_nonneg_right hls hFn
      _ = s * (R * Fn) := by ring
      _ ≤ s * D := mul_le_mul_of_nonneg_left hRF hs0
  have hSrcF : Src * Fn ≤ 2 * (s * D) := by
    calc Src * Fn ≤ (2 * l) * Fn := mul_le_mul_of_nonneg_right hSrc hFn
      _ = 2 * (l * Fn) := by ring
      _ ≤ 2 * (s * D) := by linarith only [hlF]
  have hSF : uS * Fn ≤ D := (mul_le_mul_of_nonneg_right huS hFn).trans hRF
  have hD₀' : D₀ ≤ (C₁ + 2) * (M * D) := by
    have e1 : (C₁ + 2) * (M * D) = C₁ * M * D + 2 * (M * D) := by ring
    linarith only [hD₀, hA, hGn, hSF, hDM, e1]
  -- retained cubes
  have hMs' : Ms ≤ (C₁ + 4) * (M ^ 2 * D) * (e + s) := by
    have h1 : (e + θ) * D₀ ≤ (e + s) * ((C₁ + 2) * (M * D)) :=
      mul_le_mul (by linarith only [hθ]) hD₀' hD₀0 (by positivity)
    have h2 : (e + θ) * D₀ + Src * Fn ≤ (e + s) * ((C₁ + 2) * (M * D)) + 2 * (s * D) :=
      add_le_add h1 hSrcF
    have h3 : M * ((e + θ) * D₀ + Src * Fn) ≤
        M * ((e + s) * ((C₁ + 2) * (M * D)) + 2 * (s * D)) :=
      mul_le_mul_of_nonneg_left h2 hM0
    have h4 : M * ((e + s) * ((C₁ + 2) * (M * D)) + 2 * (s * D)) =
        (C₁ + 2) * (e + s) * (M ^ 2 * D) + 2 * s * (M * D) := by ring
    have h5 : 2 * s * (M * D) ≤ 2 * (e + s) * (M ^ 2 * D) := by
      have : s * (M * D) ≤ (e + s) * (M ^ 2 * D) :=
        mul_le_mul (by linarith only [he]) hMD (by positivity) (by positivity)
      linarith only [this]
    have h6 : (C₁ + 2) * (e + s) * (M ^ 2 * D) + 2 * (e + s) * (M ^ 2 * D) =
        (C₁ + 4) * (M ^ 2 * D) * (e + s) := by ring
    linarith only [hMs, h3, h4, h5, h6]
  -- current
  have hQ' : Q ≤ 5 * (C₁ + 1) * (M ^ 2 * D) := by
    have h1 : A + uS * Fn ≤ (C₁ + 1) * (M * D) := by
      have e1 : (C₁ + 1) * (M * D) = C₁ * M * D + M * D := by ring
      linarith only [hA, hSF, hDM, e1]
    have h2 : 5 * κC * (A + uS * Fn) ≤ 5 * M * ((C₁ + 1) * (M * D)) :=
      mul_le_mul (by linarith only [hκ]) h1 (by positivity) (by positivity)
    have h3 : 5 * M * ((C₁ + 1) * (M * D)) = 5 * (C₁ + 1) * (M ^ 2 * D) := by ring
    linarith only [hQ, h2, h3]
  have hP' : P ≤ (7 * C₁ + 5) * (M ^ 2 * D) := by
    have e1 : (7 * C₁ + 5) * (M ^ 2 * D) = 5 * (C₁ + 1) * (M ^ 2 * D) + 2 * (C₁ * M ^ 2 * D) := by
      ring
    linarith only [hP, hQ', hHf, e1]
  have hW' : W ≤ (C₁ + 1) * (M ^ 2 * D) := by
    have e1 : (C₁ + 1) * (M ^ 2 * D) = C₁ * M ^ 2 * D + M ^ 2 * D := by ring
    have h2 : s * D ≤ D := by nlinarith only [hs1, hD]
    linarith only [hW, hHf, hlF, h2, hDZ, e1]
  -- strip
  have hRs : (R * s + b) * P ≤ R * (s + Cb * (k' * t)) * ((7 * C₁ + 5) * (M ^ 2 * D)) := by
    have h1 : R * s + b ≤ R * (s + Cb * (k' * t)) := by
      have : R * (s + Cb * (k' * t)) = R * s + Cb * (k' * R * t) := by ring
      linarith only [hb, this]
    exact mul_le_mul h1 hP' hP0 (by positivity)
  have hRW : R * s * W ≤ R * s * ((C₁ + 1) * (M ^ 2 * D)) :=
    mul_le_mul_of_nonneg_left hW' (by positivity)
  have hRMs : R * Ms ≤ R * ((C₁ + 4) * (M ^ 2 * D) * (e + s)) :=
    mul_le_mul_of_nonneg_left hMs' hR.le
  have hsum : R * Ms + (R * s + b) * P + R * s * W ≤
      R * (M ^ 2 * D) * ((C₁ + 4) * (e + s) + (7 * C₁ + 5) * (s + Cb * (k' * t)) +
        (C₁ + 1) * s) := by
    have e1 : R * (M ^ 2 * D) * ((C₁ + 4) * (e + s) + (7 * C₁ + 5) * (s + Cb * (k' * t)) +
        (C₁ + 1) * s) = R * ((C₁ + 4) * (M ^ 2 * D) * (e + s)) +
        R * (s + Cb * (k' * t)) * ((7 * C₁ + 5) * (M ^ 2 * D)) +
        R * s * ((C₁ + 1) * (M ^ 2 * D)) := by ring
    linarith only [hRMs, hRs, hRW, e1]
  have hX : 0 ≤ e + s + k' * t := by positivity
  have hbracket : (C₁ + 4) * (e + s) + (7 * C₁ + 5) * (s + Cb * (k' * t)) + (C₁ + 1) * s ≤
      ((C₁ + 4) + (7 * C₁ + 5) * (1 + Cb) + (C₁ + 1)) * (e + s + k' * t) := by
    have hkt : 0 ≤ k' * t := by positivity
    have hC4 : 0 ≤ C₁ + 4 := by linarith only [hC₁]
    have h75 : 0 ≤ 7 * C₁ + 5 := by linarith only [hC₁]
    have hC1 : 0 ≤ C₁ + 1 := by linarith only [hC₁]
    have e1 : ((C₁ + 4) + (7 * C₁ + 5) * (1 + Cb) + (C₁ + 1)) * (e + s + k' * t) =
        (C₁ + 4) * (e + s + k' * t) + (7 * C₁ + 5) * ((1 + Cb) * (e + s + k' * t)) +
          (C₁ + 1) * (e + s + k' * t) := by ring
    have a1 : (C₁ + 4) * (e + s) ≤ (C₁ + 4) * (e + s + k' * t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hkt]) hC4
    have a3 : (C₁ + 1) * s ≤ (C₁ + 1) * (e + s + k' * t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hkt, he]) hC1
    have a2 : (7 * C₁ + 5) * (s + Cb * (k' * t)) ≤
        (7 * C₁ + 5) * ((1 + Cb) * (e + s + k' * t)) := by
      refine mul_le_mul_of_nonneg_left ?_ h75
      have : (1 + Cb) * (e + s + k' * t) = (e + s + k' * t) + Cb * (e + s + k' * t) := by ring
      have b1 : Cb * (k' * t) ≤ Cb * (e + s + k' * t) :=
        mul_le_mul_of_nonneg_left (by linarith only [he, hs0]) hCb
      linarith only [this, b1, he, hkt, hCb, hs0]
    linarith only [e1, a1, a2, a3]
  calc N0 ≤ Cg * (R * Ms + (R * s + b) * P + R * s * W) := hMain
    _ ≤ Cg * (R * (M ^ 2 * D) * ((C₁ + 4) * (e + s) + (7 * C₁ + 5) * (s + Cb * (k' * t)) +
        (C₁ + 1) * s)) := mul_le_mul_of_nonneg_left hsum hCg
    _ ≤ Cg * (R * (M ^ 2 * D) * (((C₁ + 4) + (7 * C₁ + 5) * (1 + Cb) + (C₁ + 1)) *
        (e + s + k' * t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbracket (by positivity)) hCg
    _ = _ := by unfold dualAssembleConst; ring

end IsotropicDrift.Foundations.DirichletDual
