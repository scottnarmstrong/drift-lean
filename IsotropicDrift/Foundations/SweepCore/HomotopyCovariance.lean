/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
public import IsotropicDrift.Foundations.SweepCore.MotionCutoff

/-!
# Covariance of the radial homotopies

The source-variable kernels in Section 8 obey the point action, and
the wedge expression transforms by conjugation as required in (iv).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction Bogovskii NeumannForms NewtonGreen

variable {d : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

private theorem roundKernel_sweepMotion (c x y : Vec d) (R : ℝ)
    {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hσ : ∀ i j, O i j = if i = σ j then s j else 0) (i : Fin d) :
    roundHomotopyKernel (scaledRoundDensity (T c) R (radialMollifier (1 / 8))) (T x) (T y) (σ i) =
      s i * roundHomotopyKernel (scaledRoundDensity c R (radialMollifier (1 / 8))) x y i := by
  let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
  let θ' := scaledRoundDensity (T c) R (radialMollifier (d := d) (1 / 8))
  change roundHomotopyKernel θ' (T x) (T y) (σ i) = s i * roundHomotopyKernel θ x y i
  have he : ∫ v in Ioi (0 : ℝ), v * (1 + v) ^ (d - 2) * θ' (T x + v • (T x - T y)) =
     ∫ v in Ioi (0 : ℝ), v * (1 + v) ^ (d - 2) * θ (x + v • (x - y)) := by
    have hh (v : ℝ) : θ' (T x + v • (T x - T y)) = θ (x + v • (x - y)) := by
      rw [← sweepMotion_add_smul_sub hO z x y]
      exact sweepRadialDensity_sweepMotion hO z c R _
    simp_rw [hh]
  unfold roundHomotopyKernel
  rw [he, sweepMotion_sub hO z, Pi.smul_apply, Pi.smul_apply, matVecMul_signed_apply hσ]
  simp only [smul_eq_mul]
  ring

private theorem inwardKernel_sweepMotion (c x y : Vec d) (R : ℝ)
    {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hσ : ∀ i j, O i j = if i = σ j then s j else 0) (i : Fin d) :
    inwardKernel (scaledRoundDensity (T c) R (radialMollifier (1 / 8))) (T x) (T y) (σ i) =
      s i * inwardKernel (scaledRoundDensity c R (radialMollifier (1 / 8))) x y i := by
  let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
  let θ' := scaledRoundDensity (T c) R (radialMollifier (d := d) (1 / 8))
  change inwardKernel θ' (T x) (T y) (σ i) = s i * inwardKernel θ x y i
  have he : ∫ v in Ioi (0 : ℝ), (1 + v) * v ^ (d - 2) * θ' (T y + v • (T y - T x)) =
     ∫ v in Ioi (0 : ℝ), (1 + v) * v ^ (d - 2) * θ (y + v • (y - x)) := by
    have hh (v : ℝ) : θ' (T y + v • (T y - T x)) = θ (y + v • (y - x)) := by
      rw [← sweepMotion_add_smul_sub hO z y x]
      exact sweepRadialDensity_sweepMotion hO z c R _
    simp_rw [hh]
  unfold inwardKernel inwardWeight
  rw [he, sweepMotion_sub hO z, Pi.smul_apply, Pi.smul_apply, matVecMul_signed_apply hσ]
  simp only [smul_eq_mul]
  ring

private theorem integral_skew_sweepMotion (U : Set (Vec d)) (F : Vec d → Vec d)
    {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hσ : ∀ i j, O i j = if i = σ j then s j else 0)
    (K K' : Vec d → Vec d) (hK : ∀ y i, K' (T y) (σ i) = s i * K y i) (i j : Fin d) :
    (∫ y in T '' U,
      K' y (σ i) * actVec O z F y (σ j) - K' y (σ j) * actVec O z F y (σ i)) =
        (s i * s j) * ∫ y in U, K y i * F y j - K y j * F y i := by
  rw [integral_sweepMotion_image hO z]
  simp_rw [hK, actVec_sweepMotion hO z, matVecMul_signed_apply hσ]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- The outward homotopy is covariant for the prescribed radial density. -/
theorem roundSweepHomotopy_covariant (c : Vec d) {R : ℝ} (hR : 0 < R) (F : Vec d → Vec d) :
    roundHomotopy (T c) R (scaledRoundDensity (T c) R (radialMollifier (1 / 8))) (actVec O z F) =
      actMat O z (roundHomotopy c R (scaledRoundDensity c R (radialMollifier (1 / 8))) F) := by
  have hh := hO
  obtain ⟨σ, s, _, hσ⟩ := hh
  funext y
  obtain ⟨x, rfl⟩ := (T).surjective y
  rw [actMat_sweepMotion hO z]
  ext i' j'
  obtain ⟨i, rfl⟩ := σ.surjective i'
  obtain ⟨j, rfl⟩ := σ.surjective j'
  rw [conjugate_signed_apply hσ, roundHomotopy, roundHomotopy,
    ← sweepMotion_image_euclideanBall hO z c hR]
  exact integral_skew_sweepMotion hO z _ F hσ _ _
    (fun y k => roundKernel_sweepMotion hO z c x y R hσ k) i j

/-- The inward homotopy is covariant for the prescribed radial density. -/
theorem inwardSweepHomotopy_covariant (c : Vec d) {R : ℝ} (hR : 0 < R) (F : Vec d → Vec d) :
    inwardHomotopy (T c) R (scaledRoundDensity (T c) R (radialMollifier (1 / 8))) (actVec O z F) =
      actMat O z (inwardHomotopy c R (scaledRoundDensity c R (radialMollifier (1 / 8))) F) := by
  have hh := hO
  obtain ⟨σ, s, _, hσ⟩ := hh
  funext y
  obtain ⟨x, rfl⟩ := (T).surjective y
  rw [actMat_sweepMotion hO z]
  ext i' j'
  obtain ⟨i, rfl⟩ := σ.surjective i'
  obtain ⟨j, rfl⟩ := σ.surjective j'
  rw [conjugate_signed_apply hσ, inwardHomotopy, inwardHomotopy,
    ← sweepMotion_image_euclideanBall hO z c hR]
  exact integral_skew_sweepMotion hO z _ F hσ _ _
    (fun y k => inwardKernel_sweepMotion hO z c x y R hσ k) i j

/-- Adding the skew correction to the observed potential commutes with
the action on the observation ball and both fields. -/
theorem sweepObserve_covariant (c : Vec d) {R : ℝ} (hR : 0 < R) (dom : SweepDomain)
    (F : Vec d → Vec d) (Q : Vec d → Mat d) :
    sweepObserve (T c) R dom (actVec O z F) (actMat O z Q) =
      actMat O z (sweepObserve c R dom F Q) := by
  have h (A B : Vec d → Mat d) :
      (fun x => actMat O z A x + actMat O z B x) = actMat O z (fun x => A x + B x) := by
    funext x
    unfold actMat
    rw [Matrix.mul_add, Matrix.add_mul]
  cases dom
  · unfold sweepObserve
    dsimp only
    rw [roundSweepHomotopy_covariant hO z c hR]
    exact h _ _
  · unfold sweepObserve
    dsimp only
    rw [inwardSweepHomotopy_covariant hO z c hR]
    exact h _ _

end IsotropicDrift.Foundations.SweepCore
