/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeAffine
public import Homogenization.Sobolev.Foundations.WeakHessianEuclidean
public import PDEFoundation.Sobolev.WeakDerivative.Affine
import PDEFoundation.Sobolev.WeakDerivative.Algebra
import PDEFoundation.Measure.MeanLpBoundTransport
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge

/-! # Covariance of the cube Hessian estimate

The gradient of the pulled-back solution has the same
amplitude as the original gradient. Its Hessian and the scalar Poisson
datum both acquire one factor of the cube side length.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

local notation "U₀" => Homogenization.openCubeSet (Homogenization.originCube d 0)

private theorem cube_forward_inverse {R : ℝ} (hR : 0 < R) (z x : Vec d) :
    R • (R⁻¹ • (x - z)) + z = x := by
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]

private theorem volume_cube (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (Extension.openCube z (R / 2)) = ENNReal.ofReal (R ^ d) := by
  rw [open_cube_eq_translate_dilate z hR, volume_translateSet_eq, volume_smul_set_of_nonneg hR.le,
    Homogenization.volume_openCubeSet_originCube_zero, mul_one]

/-- Transport a normalized set integral to the centered unit cube. -/
theorem integral_comp_cube_affine (z : Vec d) {R : ℝ} (hR : 0 < R) (f : Vec d → ℝ) :
    (∫ x in U₀, f (R • x + z)) = ∫ x, f x ∂normalizedVolumeOn (Extension.openCube z (R / 2)) := by
  let e := (Homeomorph.smulOfNeZero R hR.ne' : Vec d ≃ₜ Vec d).trans (Homeomorph.addRight z)
  have hp := measure_preserving_cube_affine z hR
  rw [normalized_volume_unit_cube] at hp
  exact hp.integral_comp e.toMeasurableEquiv.measurableEmbedding f

/-- On a fixed cube the same estimate holds in ordinary restricted volume
with the same constant, since both sides have the same exponent. -/
theorem eLpNorm_on_cube_le_of_mean_le (z : Vec d) {R : ℝ} (hR : 0 < R)
    {p K : ENNReal} {f g : Vec d → ℝ} :
    let U := Extension.openCube z (R / 2)
    eLpNorm f p (normalizedVolumeOn U) ≤ K * eLpNorm g p (normalizedVolumeOn U) →
      eLpNorm f p (volumeOn U) ≤ K * eLpNorm g p (volumeOn U) := by
  dsimp only
  have hpos : 0 < volume (Extension.openCube z (R / 2)) := by
    rw [volume_cube z hR]
    positivity
  have htop : volume (Extension.openCube z (R / 2)) < ⊤ := by
    rw [volume_cube z hR]
    exact ENNReal.ofReal_lt_top
  exact eLpNorm_le_of_eLpMeanNorm_le_of_volume_le hpos htop hpos htop le_rfl

/-- An equality of physical cube integrals gives the corresponding normalized identity. -/
theorem integral_normalized_volume_eq_of_setIntegral_eq {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : (∫ x in U, f x) = ∫ x in U, g x) :
    (∫ x, f x ∂normalizedVolumeOn U) = ∫ x, g x ∂normalizedVolumeOn U := by
  simp only [normalizedVolumeOn, integral_smul_measure, h]

/-- Pulling a scalar datum back with one factor of the side length preserves
square integrability and multiplies its normalized norm by the side length. -/
theorem cube_affine_poisson_datum (z : Vec d) {R : ℝ} (hR : 0 < R)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volumeOn (Extension.openCube z (R / 2)))) :
    let U := Extension.openCube z (R / 2)
    let f := fun x : Vec d => R * F (R • x + z)
    MemLp f 2 (volumeOn U₀) ∧
      (eLpNorm f 2 (volumeOn U₀)).toReal =
        R * (eLpNorm F 2 (normalizedVolumeOn U)).toReal := by
  have hvol : 0 < volume (Extension.openCube z (R / 2)) := by
    rw [volume_cube z hR]
    positivity
  have hFn : MemLp F 2 (normalizedVolumeOn (Extension.openCube z (R / 2))) := hF.smul_measure (c := (volume (Extension.openCube z (R / 2)))⁻¹)
    (ENNReal.inv_ne_top.mpr hvol.ne')
  have hp := measure_preserving_cube_affine z hR
  rw [normalized_volume_unit_cube] at hp
  let g := F ∘ (fun x : Vec d => R • x + z)
  have hg := hFn.comp_measurePreserving hp
  refine ⟨hg.const_smul R, ?_⟩
  change (eLpNorm (R • g) 2 (volumeOn U₀)).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving hFn.aestronglyMeasurable hp,
    ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_pos hR, ENNReal.toReal_ofReal hR.le]

private theorem matrix_frobenius_smul (r : ℝ) (A : Mat d) :
    Homogenization.matrixFrobeniusMagnitude (fun i j => r * A i j) =
      |r| * Homogenization.matrixFrobeniusMagnitude A := by
  unfold Homogenization.matrixFrobeniusMagnitude
  simp only [mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

/-- Transport a unit-cube weak Hessian and its normalized Frobenius estimate
back to the physical cube. This applies to either boundary condition. -/
theorem exists_cube_hessian_of_affine_pullback
    (z : Vec d) {R C : ℝ} (hR : 0 < R)
    {g : Vec d → Vec d} {v : Homogenization.H1Function U₀}
    (hg : ∀ x : Vec d, v.grad x = g (R • x + z))
    (H : Homogenization.HasWeakHessianOn U₀ v)
    {F : Vec d → ℝ}
    (hH : eLpNorm H.frobeniusMagnitude 2 (volumeOn U₀) ≤
      ENNReal.ofReal (C * R) * eLpNorm F 2 (normalizedVolumeOn (Extension.openCube z (R / 2)))) :
    let U := Extension.openCube z (R / 2)
    ∃ K : Vec d → Mat d,
      (∀ i j, HasWeakPartialDerivOn U j (fun x => g x i) (fun x => K x i j)) ∧
      (∀ i j, MemLp (fun x => K x i j) 2 (volumeOn U)) ∧
      eLpNorm (fun x => Homogenization.matrixFrobeniusMagnitude (K x))
          2 (normalizedVolumeOn U) ≤ ENNReal.ofReal C * eLpNorm F 2 (normalizedVolumeOn U) := by
  let U := Extension.openCube z (R / 2)
  let T := fun x : Vec d => R⁻¹ • (x - z)
  let K := fun (x : Vec d) (i j : Fin d) => R⁻¹ * H.hess i j (T x)
  have hp := measure_preserving_cube_affine_inv z hR
  rw [normalized_volume_unit_cube] at hp
  have hUtop : volume U ≠ ⊤ := (volume_cube z hR).trans_ne ENNReal.ofReal_ne_top
  have hUpos : 0 < volume U := by
    rw [show volume U = ENNReal.ofReal (R ^ d) from volume_cube z hR]
    positivity
  refine ⟨K, ?_, ?_, ?_⟩
  · intro i j
    have h : HasWeakPartialDerivOn U₀ j (fun x => v.grad x i) (H.hess i j) := H.weak_second i j
    have h' := (((h.dilate_of_pos hR).translate z).smul R⁻¹)
    rw [← open_cube_eq_translate_dilate z hR] at h'
    convert h' using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, hg, cube_forward_inverse hR,
      inv_mul_cancel_left₀ hR.ne']
  · intro i j
    have hm : MemLp (fun x => H.hess i j (T x)) 2 (normalizedVolumeOn U) :=
      (H.hess_memL2 i j).comp_measurePreserving hp
    have hm' := (hm.const_smul R⁻¹).smul_measure hUtop
    rw [volume_smul_normalizedVolumeOn_eq_volumeOn hUpos (lt_top_iff_ne_top.mpr hUtop)] at hm'
    exact hm'
  · let m := H.frobeniusMagnitude ∘ T
    have hmag : (fun x => Homogenization.matrixFrobeniusMagnitude (K x)) = R⁻¹ • m := by
      funext x
      change Homogenization.matrixFrobeniusMagnitude (fun i j => R⁻¹ * H.hess i j (T x)) =
        R⁻¹ * H.frobeniusMagnitude (T x)
      rw [matrix_frobenius_smul R⁻¹ (fun i j => H.hess i j (T x)), abs_of_pos (inv_pos.mpr hR)]
      rfl
    have hHm : MemLp H.frobeniusMagnitude 2 (volumeOn U₀) := by
      change MemLp H.frobeniusMagnitude 2 (Homogenization.volumeMeasureOn U₀)
      rw [← Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
      exact H.frobeniusMagnitude_memLp_normalizedCubeMeasure _
    rw [hmag, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hHm.aestronglyMeasurable hp]
    refine (mul_le_mul_right hH _).trans_eq ?_
    rw [← mul_assoc, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hR),
      ← ENNReal.ofReal_mul (inv_pos.mpr hR).le]
    congr 2
    rw [mul_comm C, inv_mul_cancel_left₀ hR.ne']

end IsotropicDrift.Foundations.CZ
