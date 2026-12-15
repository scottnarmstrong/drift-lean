/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.FourierEnvelope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Affine changes of variables in the native Fourier transform

The scale operators combine a convolution at scale `t` with the
dilation `1 + t`. The affine change of variables gives their spectral formula.
-/

public section

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The complex phase of the Fourier transform in native variables. -/
@[expose] noncomputable def nativePhase {d : ℕ} (x ξ : Vec d) : ℂ :=
  Real.fourierChar (-⟪Internal.toHilbert x, Internal.toHilbert ξ⟫)

/-- The native transform is integration against its phase. -/
theorem nativeFourier_eq_integral_phase {d : ℕ} (f : Vec d → ℂ) (ξ : Vec d) :
    nativeFourier f ξ = ∫ x, nativePhase x ξ * f x := by
  rw [nativeFourier, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul, Function.comp_apply]
  exact Internal.measurePreserving_toHilbert_symm.integral_comp
    Internal.toHilbert.symm.toHomeomorph.measurableEmbedding
    (fun x => nativePhase x ξ * f x)

/-- The Fourier phase has unit norm. -/
theorem norm_nativePhase {d : ℕ} (x ξ : Vec d) : ‖nativePhase x ξ‖ = 1 :=
  Circle.norm_coe _

/-- The Fourier phase is continuous in its spatial argument. -/
theorem continuous_nativePhase_left {d : ℕ} (ξ : Vec d) :
    Continuous (fun x => nativePhase x ξ) := by
  have h : Continuous (fun x : Vec d =>
      -⟪Internal.toHilbert x, Internal.toHilbert ξ⟫) :=
    ((Internal.toHilbert (d := d)).continuous.inner continuous_const).neg
  unfold nativePhase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp h)

/-- An affine dilation of the argument scales the frequency and contributes
the spatial offset phase and the exact volume Jacobian. -/
theorem integral_phase_mul_affine {d : ℕ} (f : Vec d → ℂ) (b ξ : Vec d)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, nativePhase x ξ * f (r • x - b)) =
      (↑((r ^ d)⁻¹) : ℂ) * nativePhase b (r⁻¹ • ξ) * nativeFourier f (r⁻¹ • ξ) := by
  let g : Vec d → ℂ := fun z => nativePhase z (r⁻¹ • ξ) * f (z - b)
  have he (x : Vec d) : nativePhase (r • x) (r⁻¹ • ξ) = nativePhase x ξ := by
    simp only [nativePhase, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hadd (z : Vec d) : nativePhase (z + b) (r⁻¹ • ξ) =
      nativePhase b (r⁻¹ • ξ) * nativePhase z (r⁻¹ • ξ) := by
    simp only [nativePhase, map_add, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul, mul_comm]
  have hchange : (∫ x, g (r • x)) = (r ^ d)⁻¹ • ∫ z, g z := by
    rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le), Module.finrank_fin_fun]
  have hshift : (∫ z, g z) = ∫ z, g (z + b) :=
    (integral_add_right_eq_self g b).symm
  calc
    _ = ∫ x, g (r • x) := by simp only [g, he]
    _ = _ := by
      rw [hchange, hshift]
      simp only [g, hadd, add_sub_cancel_right, mul_assoc, integral_const_mul,
        ← nativeFourier_eq_integral_phase, Complex.real_smul]

/-- Scaling the argument of the second frequency factor can equivalently be
placed in the first argument of the phase. -/
theorem nativePhase_smul_left_eq_smul_right {d : ℕ} (r : ℝ) (x ξ : Vec d) :
    nativePhase (r • x) ξ = nativePhase x (r • ξ) := by
  simp only [nativePhase, map_smul, real_inner_smul_left, real_inner_smul_right]

end IsotropicDrift.Foundations.DeRham
