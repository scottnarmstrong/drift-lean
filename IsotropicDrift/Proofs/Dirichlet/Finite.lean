/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Finiteness and `L²` norms on the cube

Auxiliary facts for the normalized form of the conclusion of `t.dirichlet`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- The volume-normalized norm of an `L^p` function on a cube is finite. -/
theorem avgLpNorm_ne_top_of_memLp (z : Vec d) {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} {X : Vec d → ℝ}
    (hX : MemLp X p (volume.restrict (cube z R))) : avgLpNorm p (cube z R) X ≠ ⊤ := by
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm p (PoincareForms.volume_cube_lt_top z hR).ne]
  refine ENNReal.mul_ne_top ?_ hX.eLpNorm_ne_top
  refine ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ?_
  rw [PoincareForms.volume_cube z hR]
  exact ENNReal.inv_ne_top.mpr (by simp; positivity)

/-- The gradient of a `W^{1,p}` function has finite normalized `L^p` norm on a cube. -/
theorem avgLpNorm_grad_ne_top (z : Vec d) {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞}
    (g : W1pFunction (cube z R) p) :
    avgLpNorm p (cube z R) (fun x => vecEuclideanNorm (g.grad x)) ≠ ⊤ :=
  avgLpNorm_ne_top_of_memLp z hR (GradMemLpOn.memLp_vecEuclideanNorm g.gradMemLp)

/-- The Hölder seminorm is monotone in the set. -/
theorem holderSeminorm_mono' {S T : Set (Vec d)} (h : S ⊆ T) (s : ℝ) (f : Vec d → ℝ) :
    holderSeminorm S s f ≤ holderSeminorm T s f := by
  unfold holderSeminorm
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (h hx) (le_iSup_of_le y
    (le_iSup_of_le (h hy) (le_iSup_of_le hxy le_rfl))))

/-- `‖X‖_{L²(U)} = |U|^{1/2} ‖X‖_{L̲²(U)}` on the cube. -/
theorem sqrt_integral_sq_eq_mul_avg (z : Vec d) {R : ℝ} (hR : 0 < R) {X : Vec d → ℝ}
    (hX : MemLp X 2 (volume.restrict (cube z R))) :
    Real.sqrt (∫ x in cube z R, X x ^ 2) =
      R ^ ((d : ℝ) / 2) * (avgLpNorm 2 (cube z R) X).toReal := by
  rw [← ConstitutiveCore.toReal_eLpNorm_two_eq_sqrt_sq hX,
    PoincareForms.avgLpNorm_eq_mul_eLpNorm 2 (PoincareForms.volume_cube_lt_top z hR).ne,
    ENNReal.toReal_mul, PoincareForms.volume_cube z hR]
  have he : ((1 : ℝ≥0∞) / 2).toReal = 2⁻¹ := by
    rw [one_div, ENNReal.toReal_inv]; simp
  have hpow : (((ENNReal.ofReal (R ^ d))⁻¹) ^ ((1 : ℝ≥0∞) / 2).toReal).toReal =
      (R ^ ((d : ℝ) / 2))⁻¹ := by
    rw [he, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 3
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The gradient of an `H¹` function: `L²` norm and normalized norm on the cube. -/
theorem memLp_two_grad_norm (z : Vec d) {R : ℝ} (f : H1Function (cube z R)) :
    MemLp (fun x => vecEuclideanNorm (f.grad x)) 2 (volume.restrict (cube z R)) :=
  f.gradMemL2.memLp_vecEuclideanNorm

theorem sqrt_integral_vecNormSq_eq_mul_avg (z : Vec d) {R : ℝ} (hR : 0 < R)
    (f : H1Function (cube z R)) :
    Real.sqrt (∫ x in cube z R, vecNormSq (f.grad x)) =
      R ^ ((d : ℝ) / 2) *
        (avgLpNorm 2 (cube z R) (fun x => vecEuclideanNorm (f.grad x))).toReal := by
  rw [← sqrt_integral_sq_eq_mul_avg z hR (memLp_two_grad_norm z f)]
  congr 2
  funext x
  exact (vecEuclideanNorm_sq _).symm

end IsotropicDrift.Proofs.Dirichlet
