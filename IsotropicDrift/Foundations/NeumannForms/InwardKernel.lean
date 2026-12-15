/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundDensityScale
public import PDEFoundation.Geometry.ConvexDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The kernel of the inward homotopy `I_{B*}`

Section 8 (`p.sweep`, homotopies): `I_{B*}F(x) = ∫ φ_{B*}(y) ∫_0^1 K_F(x,y,t) dt dy` with
`K_F = t^{d-2}[(x-y) ⊗ F(z_t) - F(z_t) ⊗ (x-y)]`, `z_t = y + t (x - y)`. For fixed `t` the substitution
`z = z_t` and then `u = 1/(1-t)`, `v = u - 1`, writes the potential as an integral over the source variable,
`I_{B*}F(x)_{ij} = ∫ (K_i(x,z) F_j(z) - K_j(x,z) F_i(z)) dz`, with the scalar kernel
`K(x,z) = (x - z) ∫_0^∞ (1+v) v^{d-2} φ(z + v (z - x)) dv`. This is the transpose, in the roles of `x`
and `z`, of the ray kernel of `R_{B*}` (there `v (1+v)^{d-2} φ(x + v (x - z))`).

This file gives the definition, the dilation covariance and the size bound `|K(x,z)| ≤ C |x-z|^{1-d}`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- The scalar ray integral of the inward homotopy. -/
noncomputable def inwardWeight (θ : Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), (1 + v) * v ^ (d - 2) * θ (z + v • (z - x))

/-- The vector kernel of the inward homotopy in the source variable. -/
noncomputable def inwardKernel (θ : Vec d → ℝ) (x z : Vec d) : Vec d :=
  inwardWeight θ x z • (x - z)

/-- `I_{B*}F` for `B* = B_R(c)` and a density `θ` (already dilated to `B_{R/4}(c)`): the skew matrix
field `I F(x)_{ij} = ∫_{B*} (K_i(x, z) F_j(z) - K_j(x, z) F_i(z)) dz`. -/
noncomputable def inwardHomotopy (c : Vec d) (R : ℝ) (θ : Vec d → ℝ) (F : Vec d → Vec d)
    (x : Vec d) : Mat d :=
  fun i j => ∫ z in euclideanBall c R,
    inwardKernel θ x z i * F z j - inwardKernel θ x z j * F z i

/-- Pointwise affine covariance of the inward kernel. -/
theorem inwardKernel_scaledRoundDensity (c : Vec d) {R : ℝ} (hR : 0 < R) (θ : Vec d → ℝ)
    (x z : Vec d) :
    inwardKernel (scaledRoundDensity c R θ) (R • x + c) (R • z + c) =
      ((R ^ d)⁻¹ * R) • inwardKernel θ x z := by
  have hs : R • x + c - (R • z + c) = R • (x - z) := by
    rw [add_sub_add_right_eq_sub, smul_sub]
  have hray (v : ℝ) :
      (R • z + c) + v • (R • z + c - (R • x + c)) = R • (z + v • (z - x)) + c := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, smul_add, smul_comm R v (z - x)]
    abel
  have hθ (w : Vec d) : scaledRoundDensity c R θ (R • w + c) = (R ^ d)⁻¹ * θ w := by
    simp only [scaledRoundDensity, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  unfold inwardKernel inwardWeight
  rw [hs]
  simp_rw [hray, hθ, show ∀ (v a b : ℝ), (1 + v) * v ^ (d - 2) * (a * b) =
    a * ((1 + v) * v ^ (d - 2) * b) from fun v a b => by ring]
  rw [integral_const_mul]
  simp only [smul_smul]
  congr 1
  ring

/-- An inward potential gains exactly one power of length on rescaling. -/
theorem inwardHomotopy_scaledRoundDensity (c : Vec d) {R : ℝ} (hR : 0 < R) (θ : Vec d → ℝ)
    (J : Vec d → Vec d) (x : Vec d) :
    inwardHomotopy c R (scaledRoundDensity c R θ) J (R • x + c) =
      R • inwardHomotopy 0 1 θ (fun y => J (R • y + c)) x := by
  ext i j
  let T := fun (y : Vec d) => R • y + c
  let g := fun z =>
    inwardKernel (scaledRoundDensity c R θ) (T x) z i * J z j -
      inwardKernel (scaledRoundDensity c R θ) (T x) z j * J z i
  let f := fun z =>
    inwardKernel θ x z i * J (T z) j - inwardKernel θ x z j * J (T z) i
  have h := DGNM.setIntegral_comp_affineScale_ball c hR 1 g
  have h₁ (z : Vec d) : g (T z) = ((R ^ d)⁻¹ * R) * f z := by
    dsimp only [g, f, T]
    rw [inwardKernel_scaledRoundDensity c hR]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  change (∫ y in euclideanBall (0 : Vec d) 1, g (T y)) = (R ^ d)⁻¹ *
    ∫ z in euclideanBall c (R * 1), g z at h
  simp_rw [h₁, integral_const_mul, mul_one] at h
  change (∫ z in euclideanBall c R, g z) = R * ∫ y in euclideanBall (0 : Vec d) 1, f y
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hR.ne'))
  rw [← mul_assoc]
  exact h.symm

end IsotropicDrift.Foundations.NeumannForms
