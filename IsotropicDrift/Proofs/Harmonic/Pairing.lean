/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Euler.L2Limit
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-! # Local weak pairings for harmonic approximation -/

public section

open PDE Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Cauchy–Schwarz for the real integral with Euclidean vector norms. -/
theorem abs_integral_dot_le_norms {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : GradMemL2On U F) (hG : GradMemL2On U G) :
    |∫ y in U, vecDot (F y) (G y)| ≤
      (eLpNorm (fun y => vecEuclideanNorm (F y)) 2 (volumeOn U)).toReal *
        (eLpNorm (fun y => vecEuclideanNorm (G y)) 2 (volumeOn U)).toReal := by
  let f := fun y => vecEuclideanNorm (F y)
  let g := fun y => vecEuclideanNorm (G y)
  have hfm : MemLp f 2 (volumeOn U) := hF.memLp_vecEuclideanNorm
  have hgm : MemLp g 2 (volumeOn U) := hG.memLp_vecEuclideanNorm
  calc
    _ ≤ ∫ y in U, ‖vecDot (F y) (G y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in U, f y * g y := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hfm.integrable_mul hgm)
      (Eventually.of_forall fun y => by
        exact (Real.norm_eq_abs _).le.trans (abs_vecDot_le_vecEuclideanNorm_mul _ _))
    _ ≤ _ := (le_abs_self _).trans (PDE.abs_integral_mul_le_eLpNorm_two hfm hgm)

/-- A weak flux equation restricts from an open domain to an open subset. -/
theorem harmonic_weak_flux_restrict {U V : Set (Vec d)} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) {J : Vec d → Vec d}
    (hJ : ∀ φ : H10Function U, ∫ y in U, vecDot (J y) (φ.grad y) = 0)
    (φ : H10Function V) : ∫ y in V, vecDot (J y) (φ.grad y) = 0 := by
  have he := hJ (φ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at he
  have hpoint (y : Vec d) : vecDot (J y) (V.indicator φ.grad y) =
      V.indicator (fun z => vecDot (J z) (φ.grad z)) y := by
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  simp only [hpoint] at he
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at he

/-- Different Sobolev representatives agreeing on an open set have the
same weak gradient almost everywhere there. -/
theorem harmonic_grad_ae_eq_on {U V E : Set (Vec d)}
    (hE : IsOpen E) (hEU : E ⊆ U) (hEV : E ⊆ V)
    (u : H1Function U) (v : H1Function V) (hv : EqOn u.toFun v.toFun E) :
    u.grad =ᵐ[volumeOn E] v.grad := by
  let uE := u.restrict hE hEU
  let vE := v.restrict hE hEV
  have he : uE.toFun =ᵐ[volumeOn E] vE.toFun :=
    (ae_restrict_mem hE.measurableSet).mono fun _ hz => hv hz
  exact Foundations.RoughDrift.grad_ae_eq_of_ae_eq hE uE vE he

/-- An integrand vanishing almost everywhere off a measurable set can be
integrated on its intersection with the ambient domain. -/
theorem harmonic_integral_restrict_of_zero {U S : Set (Vec d)} (hS : MeasurableSet S)
    (hSU : S ⊆ U) {f : Vec d → ℝ}
    (hzero : ∀ᵐ y ∂volumeOn U, y ∉ S → f y = 0) :
    (∫ y in U, f y) = ∫ y in S, f y := by
  have he : f =ᵐ[volumeOn U] S.indicator f := by
    filter_upwards [hzero] with y hy
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hy h]
  rw [integral_congr_ae he, integral_indicator hS, Measure.restrict_restrict_of_subset hSU]

end IsotropicDrift.Construction

end
