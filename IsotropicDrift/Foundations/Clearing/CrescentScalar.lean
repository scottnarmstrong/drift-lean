/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Foundations.Clearing.CrescentEuclideanBounds

public import IsotropicDrift.Foundations.Clearing.CrescentGradient
public import IsotropicDrift.Foundations.Poincare.CrescentFlux
public import IsotropicDrift.Foundations.Neumann.FluxAffine
import PDEFoundation.Analysis.Inequalities.Bridges.ExponentLowering

/-!
# Physical-scale scalar-to-gradient gain on the clipped crescent

Section 4 of an earlier version, proof steps
`e.annular.8`, `e.annular.8#t52-interpolation`, `eq:proof-E.4`, and
`s12.buffered-lift`. Use a Sobolev-dual flux for the centered scalar
datum and the actual Neumann gradient projection for the solution.
-/

public section

open Set MeasureTheory PDE Filter
open scoped ENNReal Topology Pointwise

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

/-- The physical crescent flux projection is uniform in its center
and radius. -/
theorem exists_eventually_gradient_projection_bound_on_scaledPhysicalCrescent
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
        ∀ (T : CoordEquiv d) (β : Vec d), a = (T.toContinuousLinearMap, β) →
          (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) → (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) →
          vecEuclideanNorm β ≤ 3 → vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 →
          ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
            let U := scaledPhysicalCrescent z R T β I 2
            ∀ (u : H1Function U) {F : Vec d → Vec d}, IsWeakSolution u 0 F →
              GradMemLpOn U (ENNReal.ofReal p) F →
              GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
                C * eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn U) := by
  obtain ⟨C, hC, hP⟩ := exists_eventually_gradient_projection_bound_on_unitPhysicalCrescent hd hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP] with a ha T β hab hT hTi hβ hsmall I z R hR W u F hu hF
  let V := physicalCrescent T β I 2
  let U := scaledPhysicalCrescent z R T β I 2
  let q := ENNReal.ofReal p
  obtain ⟨v, hv, hvSol⟩ := hu.pullback_affine_flux z hR
  have hF' : GradMemLpOn V q (fun x => F (R • x + z)) :=
    fun i => (memLp_comp_affine_iff (U := V) z hR (fun y => F y i)).mpr (hF i)
  obtain ⟨hG', hn⟩ := ha T β hab hT hTi hβ hsmall I v hvSol hF'
  refine ⟨fun i => (memLp_comp_affine_iff (U := V) z hR (fun y => u.grad y i)).mp
    (by simpa only [hv] using hG' i), ?_⟩
  let k := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / q.toReal)
  have hk₀ : 0 < ENNReal.ofReal ((R ^ d)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  have hk : k ≠ 0 := (ENNReal.rpow_pos hk₀ ENNReal.ofReal_ne_top).ne'
  have hkTop : k ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have he (G : Vec d → Vec d) :
      eLpNorm (fun x => vecEuclideanNorm (G (R • x + z))) q (volumeOn V) =
        k * eLpNorm (fun x => vecEuclideanNorm (G x)) q (volumeOn U) :=
    eLpNorm_comp_affine_eq z hR q (fun x => vecEuclideanNorm (G x))
  rw [hv, he u.grad, he F] at hn
  rw [mul_left_comm C k] at hn
  exact (ENNReal.mul_le_mul_iff_right hk hkTop).mp hn

private theorem conjExponent_le_two {p : ℝ} (hp : 2 ≤ p) :
    Real.conjExponent p ≤ 2 := by
  have hp₁ : 1 < p := by linarith
  rw [Real.conjExponent, div_le_iff₀ (sub_pos.mpr hp₁)]
  linarith only [hp]

/-- The scalar-to-Neumann-gradient bound with one derivative of gain.
The relation between the two exponents includes the endpoint required
by the buffered (L^2) construction. -/
theorem exists_eventually_scalar_gradient_bound_on_scaledPhysicalCrescent
    (hd : 3 ≤ d) {s p : ℝ} (hs : 1 < s) (hp : 2 ≤ p)
    (hgain : 1 / s - 1 / p ≤ 1 / (d : ℝ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
        ∀ (T : CoordEquiv d) (β : Vec d), a = (T.toContinuousLinearMap, β) →
          (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) → (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) →
          vecEuclideanNorm β ≤ 3 → vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 →
          ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
            let U := scaledPhysicalCrescent z R T β I 2
            ∀ (u : H1Function U) {f : Vec d → ℝ}, IsWeakSolution u f 0 →
              MeanZeroOn U f → MemLpOn U (ENNReal.ofReal s) f →
              GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
                C * ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / s))) *
                  eLpNorm f (ENNReal.ofReal s) (volumeOn U) := by
  have hp₁ : 1 < p := by linarith
  have hq : (1 : ℝ) < 2 := by norm_num
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₂ : 2 ≤ d := by omega
  have ha := Real.HolderConjugate.conjExponent hs
  have hb := Real.HolderConjugate.conjExponent hp₁
  have hpt := conjExponent_le_two hp
  have hpd : Real.conjExponent p < d := hpt.trans_lt (by linarith)
  have hstar : Real.conjExponent s ≤ sobolevConjugate d (Real.conjExponent p) := by
    have hpos : 0 < sobolevConjugate d (Real.conjExponent p) :=
      sobolevConjugate_pos hb.symm.pos hpd
    apply (inv_le_inv₀ hpos ha.symm.pos).mp
    have he : (sobolevConjugate d (Real.conjExponent p))⁻¹ =
        (Real.conjExponent p)⁻¹ - (d : ℝ)⁻¹ := by
      unfold sobolevConjugate
      field_simp [hb.symm.pos.ne', (sub_pos.mpr hpd).ne', (by positivity : (d : ℝ) ≠ 0)]
    rw [he]
    have h₁ := ha.inv_add_inv_eq_one
    have h₂ := hb.inv_add_inv_eq_one
    simp only [one_div] at hgain
    linarith only [hgain, h₁, h₂]
  obtain ⟨C₁, hC₁, hP⟩ := exists_eventually_gradient_projection_bound_on_scaledPhysicalCrescent hd₂ hp
  obtain ⟨C₂, hC₂, hFlux⟩ :=
    exists_uniform_flux_on_scaledPhysicalCrescent hd₂ hq (3 * max 1 (Real.sqrt d)) hp₁ hpd ha hstar
  refine ⟨C₁ * C₂, ENNReal.mul_lt_top hC₁ hC₂.lt_top, ?_⟩
  filter_upwards [hP] with a haP T β hab hT hTi hβ hsmall I z R hR W u f hu hzero hf
  have hsmall' : vecNormSq (T.symm β) ≤ (1 / (4 * 2 : ℝ)) ^ 2 := by norm_num at hsmall ⊢; exact hsmall
  obtain ⟨F, hF, hFn, hPair⟩ := hFlux T β (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hT)
    (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hTi)
    (norm_le_three_mul_max_of_vecEuclideanNorm_le hβ) hsmall' I z R hR hf hzero
  let U := scaledPhysicalCrescent z R T β I 2
  have hfin : volume U < ∞ :=
    (isOpen_bounded_scaledPhysicalCrescent hq T β z I hR).2.measure_lt_top
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have ht₂ : ENNReal.ofReal (Real.conjExponent p) ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hpt
  have hWeak : IsWeakSolution u 0 F := by
    refine ⟨MemLp.zero, fun i => (hF i).mono_exponent hp₂, fun w => ?_⟩
    have hw : (∫ x in U, vecDot (F x) (w.grad x)) = ∫ x in U, f x * w x :=
      hPair (Ch1Bridges.H1Function.toW1p hfin.ne ht₂ w)
    have h : (∫ x in U, vecDot (u.grad x) (w.grad x)) = ∫ x in U, f x * w x := by
      simpa only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
        using hu.2.2 w
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using h.trans hw.symm
  obtain ⟨hG, hGn⟩ := haP T β hab hT hTi hβ hsmall I z R hR u hWeak hF
  exact ⟨hG, hGn.trans ((mul_le_mul_right hFn C₁).trans_eq (by simp only [mul_assoc, eLpNormOn]; rfl))⟩

end IsotropicDrift.Foundations.Clearing
