/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Cube
public import PDEFoundation.Measure.AffineNormalizedVolume
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
public import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
public import Homogenization.Sobolev.H1.Translation

/-! # Affine coordinates for the cube Poisson estimates

A cube of full side length (R) is the affine image of
CoarseGraining's centered unit cube.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

local notation "U₀" => Homogenization.openCubeSet (Homogenization.originCube d 0)

/-- The open cube of side (R) is the translated (R)-dilate of the unit cube. -/
theorem open_cube_eq_translate_dilate (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Extension.openCube z (R / 2) = translateSet z (R • U₀) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  have hpre : x - z ∈ R • U₀ ↔ R⁻¹ • (x - z) ∈ U₀ := by
    constructor
    · rintro ⟨y, hy, h⟩
      rw [← h, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact hy
    · intro hx
      exact ⟨_, hx, by simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
  rw [hpre, Homogenization.mem_openCubeSet_originCube_iff]
  simp only [zpow_zero, mul_one, Extension.openCube, Homogenization.Box, mem_univ_pi, mem_Ioo,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← div_eq_inv_mul]
  constructor
  · intro h i
    exact ⟨(lt_div_iff₀ hR).2 (by linarith [(h i).1]),
      (div_lt_iff₀ hR).2 (by linarith [(h i).2])⟩
  · intro h i
    exact ⟨by linarith [(lt_div_iff₀ hR).1 (h i).1],
      by linarith [(div_lt_iff₀ hR).1 (h i).2]⟩

/-- The affine cube parametrization preserves normalized volume. -/
theorem measure_preserving_cube_affine (z : Vec d) {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (fun x : Vec d => R • x + z)
      (normalizedVolumeOn U₀) (normalizedVolumeOn (Extension.openCube z (R / 2))) := by
  rw [open_cube_eq_translate_dilate z hR]
  exact measurePreserving_smul_addRight_normalizedVolumeOn hR z U₀

/-- The inverse affine cube parametrization preserves normalized volume. -/
theorem measure_preserving_cube_affine_inv (z : Vec d) {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (fun x : Vec d => R⁻¹ • (x - z))
      (normalizedVolumeOn (Extension.openCube z (R / 2))) (normalizedVolumeOn U₀) := by
  rw [open_cube_eq_translate_dilate z hR]
  exact (measurePreserving_inv_smul_normalizedVolumeOn_smul_set hR U₀).comp
    (measurePreserving_subRight_normalizedVolumeOn_translateSet z (R • U₀))

/-- Normalized volume on the centered unit cube is ordinary restricted volume. -/
theorem normalized_volume_unit_cube (d : ℕ) :
    let U := Homogenization.openCubeSet (Homogenization.originCube d 0)
    normalizedVolumeOn U = volumeOn U := by
  dsimp only
  rw [normalizedVolumeOn, Homogenization.volume_openCubeSet_originCube_zero, inv_one, one_smul]

/-- CoarseGraining's representative of an EllipticRegularityLean (H^1) function preserves values and
weak gradient coordinates pointwise. -/
@[expose] def h1ToCoarseGraining {U : Set (Vec d)} (u : H1Function U) :
    Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

/-- CoarseGraining's representative of an EllipticRegularityLean zero-trace (H^1) function uses the
same compactly supported smooth approximants. -/
@[expose] def h10ToCoarseGraining {U : Set (Vec d)} (u : H10Function U) :
    Homogenization.H10Function U where
  toH1Function := h1ToCoarseGraining u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

end IsotropicDrift.Foundations.CZ
