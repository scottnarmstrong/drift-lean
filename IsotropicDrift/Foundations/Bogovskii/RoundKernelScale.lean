/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyValues
public import PDEFoundation.PDE.DGNM.ScalingMeasure

/-!
# Affine covariance of the supported round homotopy

Section 4 of an earlier version and Section 9 of an earlier version.
The mass-one averaging density scales by the inverse volume factor.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Translate and dilate an averaging density with the mass-preserving factor. -/
@[expose] noncomputable def scaledRoundDensity {d : ℕ} (c : Vec d) (R : ℝ)
    (θ : Vec d → ℝ) (x : Vec d) : ℝ := (R ^ d)⁻¹ * θ (R⁻¹ • (x - c))

/-- Pointwise affine covariance of the source-variable skew kernel. -/
theorem roundHomotopyKernel_scaledRoundDensity {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (θ : Vec d → ℝ) (x z : Vec d) :
    roundHomotopyKernel (scaledRoundDensity c R θ) (R • x + c) (R • z + c) =
      ((R ^ d)⁻¹ * R) • roundHomotopyKernel θ x z := by
  have hs : R • x + c - (R • z + c) = R • (x - z) := by
    rw [add_sub_add_right_eq_sub, smul_sub]
  have hray (v : ℝ) :
      (R • x + c) + v • (R • (x - z)) = R • (x + v • (x - z)) + c := by
    rw [smul_add, smul_comm R v (x - z)]
    abel
  have hθ (w : Vec d) : scaledRoundDensity c R θ (R • w + c) = (R ^ d)⁻¹ * θ w := by
    simp only [scaledRoundDensity, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  unfold roundHomotopyKernel
  rw [hs]
  simp_rw [hray, hθ, show ∀ (v a b : ℝ), v * (1 + v) ^ (d - 2) * (a * b) =
    a * (v * (1 + v) ^ (d - 2) * b) from fun v a b => by ring]
  rw [integral_const_mul]
  simp only [smul_smul]
  congr 1
  ring

/-- A round skew potential gains exactly one power of length on rescaling. -/
theorem roundHomotopy_scaledRoundDensity {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d) :
    roundHomotopy c R (scaledRoundDensity c R θ) J (R • x + c) =
      R • roundHomotopy 0 1 θ (fun y => J (R • y + c)) x := by
  ext i j
  let T := fun (y : Vec d) => R • y + c
  let g := fun z =>
    roundHomotopyKernel (scaledRoundDensity c R θ) (T x) z i * J z j -
      roundHomotopyKernel (scaledRoundDensity c R θ) (T x) z j * J z i
  let f := fun z =>
    roundHomotopyKernel θ x z i * J (T z) j - roundHomotopyKernel θ x z j * J (T z) i
  have h := DGNM.setIntegral_comp_affineScale_ball c hR 1 g
  have h₁ (z : Vec d) : g (T z) = ((R ^ d)⁻¹ * R) * f z := by
    dsimp only [g, f, T]
    rw [roundHomotopyKernel_scaledRoundDensity c hR]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  change (∫ y in euclideanBall (0 : Vec d) 1, g (T y)) = (R ^ d)⁻¹ *
    ∫ z in euclideanBall c (R * 1), g z at h
  simp_rw [h₁, integral_const_mul, mul_one] at h
  change (∫ z in euclideanBall c R, g z) = R * ∫ y in euclideanBall (0 : Vec d) 1, f y
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hR.ne'))
  rw [← mul_assoc]
  exact h.symm

end IsotropicDrift.Foundations.Bogovskii
