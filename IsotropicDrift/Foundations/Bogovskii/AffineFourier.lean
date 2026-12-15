/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineAverage
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier transform of the affine average

For the Bogovskiĭ operators and the derivative estimate of the operators in
Section 2 of an earlier version and Section 4 of an earlier version.
The product formula is the affine averaging calculation used in
Duran, arXiv:1103.3718, Lemma 2.2.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Fourier character at the Euclidean frequency `ξ`, on the library carrier. -/
@[expose] noncomputable def affineFourierChar {d : ℕ} (ξ x : Vec d) : ℂ :=
  Complex.exp (((-(2 * Real.pi * vecDot x ξ) : ℝ) : ℂ) * Complex.I)

/-- The scalar Fourier integral of a real density, on the library carrier. -/
@[expose] noncomputable def affineFourier {d : ℕ} (f : Vec d → ℝ) (ξ : Vec d) : ℂ :=
  ∫ x, (f x : ℂ) * affineFourierChar ξ x

/-- The Fourier character has unit absolute value. -/
theorem norm_affineFourierChar {d : ℕ} (ξ x : Vec d) :
    ‖affineFourierChar ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The Fourier character is continuous jointly in position and frequency. -/
theorem continuous_affineFourierChar {d : ℕ} :
    Continuous (fun q : Vec d × Vec d => affineFourierChar q.1 q.2) := by
  unfold affineFourierChar vecDot
  fun_prop

private theorem vecDot_segment {d : ℕ} (ξ y z : Vec d) (s : ℝ) :
    vecDot (z + s • (y - z)) ξ = vecDot z ((1 - s) • ξ) + vecDot y (s • ξ) := by
  simp only [vecDot, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem affineFourierChar_segment {d : ℕ} (ξ y z : Vec d) (s : ℝ) :
    affineFourierChar ξ (z + s • (y - z)) =
      affineFourierChar ((1 - s) • ξ) z * affineFourierChar (s • ξ) y := by
  rw [affineFourierChar, affineFourierChar, affineFourierChar, ← Complex.exp_add,
    vecDot_segment]
  push_cast
  congr 1
  ring

/-- The Fourier integral of the time average is the time average of the two
Fourier integrals at the complementary dilated frequencies. -/
theorem affineFourier_affineAverage {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) (ξ : Vec d) :
    affineFourier (affineAverage T a f θ) ξ =
      ∫ s in T, (a s : ℂ) * (affineFourier f ((1 - s) • ξ) * affineFourier θ (s • ξ)) := by
  have hG : Continuous (affineFourierChar ξ) :=
    continuous_affineFourierChar.comp (continuous_const.prodMk continuous_id)
  have hnorm (x : Vec d) : ‖affineFourierChar ξ x‖ ≤ 1 := (norm_affineFourierChar ξ x).le
  have h :=
    integral_affineAverage_smul hfm hf hθm hθ hT hpos ha hai hG.stronglyMeasurable hnorm
  change (∫ x, ((affineAverage T a f θ x : ℝ) : ℂ) * affineFourierChar ξ x) = _
  rw [show (∫ x, ((affineAverage T a f θ x : ℝ) : ℂ) * affineFourierChar ξ x) =
      ∫ x, affineAverage T a f θ x • affineFourierChar ξ x by rfl, h]
  apply setIntegral_congr_fun hT
  intro s _
  simp only [affineFourierChar_segment, affineFourier, Complex.real_smul]
  have hinner (z : Vec d) :
      (∫ y, (θ y : ℂ) * (affineFourierChar ((1 - s) • ξ) z * affineFourierChar (s • ξ) y)) =
      affineFourierChar ((1 - s) • ξ) z *
        ∫ y, (θ y : ℂ) * affineFourierChar (s • ξ) y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  simp_rw [hinner, ← mul_assoc, integral_mul_const]
  rw [mul_assoc]

end IsotropicDrift.Foundations.Bogovskii
