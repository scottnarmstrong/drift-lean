/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# The energy bound of the uncapped trials

The estimate `e.upd.trialenergy` (Section 11): testing the equation of a trial
with the trial itself gives `‖1_G ∇φ*‖_{L²} ≤ 2 ‖f‖_{L²}` on every set `G` on which the
coefficient is coercive with constant `1/2`, when the load `f` vanishes off `G`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ} {B G : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}
  {φ : Vec d → ℝ} {dφ : Vec d → Vec d} {μ M : ℝ}

/-- A zero-data Dirichlet solution has an `H¹₀` representative, which solves the same weak
equation. -/
theorem trialCap_h10_rep (hB : IsOpen B)
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ) :
    ∃ w : H10Function B, w.toH1Function.toFun =ᵐ[volume.restrict B] φ ∧
      w.toH1Function.grad =ᵐ[volume.restrict B] dφ ∧
      ∀ ψ : H10Function B,
        IntegrableOn (fun x => vecDot (matVecMul (A x) (w.toH1Function.grad x) + F x)
          (ψ.toH1Function.grad x)) B ∧
        ∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x) + F x)
          (ψ.toH1Function.grad x) = 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨W, hW, hWu, hWD⟩, htest⟩ := h
  obtain ⟨w, hw⟩ := H1Function.memH10_of_hasSupportedSmoothApproximation W.toH1Function hW
  have hu : W.toH1Function.toFun =ᵐ[volume.restrict B] φ := by
    filter_upwards [hWu] with x hx using by simpa using hx
  have hD : W.toH1Function.grad =ᵐ[volume.restrict B] dφ := by
    filter_upwards [hWD] with x hx using by simpa using hx
  have hg : W.toH1Function.grad =ᵐ[volume.restrict B] w.toH1Function.grad :=
    grad_ae_eq_of_ae_eq hB W.toH1Function w.toH1Function
      (Filter.Eventually.of_forall fun x => (congrFun hw x).symm)
  have hwD : w.toH1Function.grad =ᵐ[volume.restrict B] dφ := hg.symm.trans hD
  have hwW : w.toH1Function.toFun =ᵐ[volume.restrict B] W.toH1Function.toFun :=
    Filter.Eventually.of_forall (congrFun hw)
  refine ⟨w, hwW.trans hu, hwD, fun ψ => ?_⟩
  obtain ⟨hi, -, he⟩ := htest ψ
  have heq : (fun x => vecDot (matVecMul (A x) (dφ x) + F x) (ψ.toH1Function.grad x))
      =ᵐ[volume.restrict B]
      fun x => vecDot (matVecMul (A x) (w.toH1Function.grad x) + F x)
        (ψ.toH1Function.grad x) := by
    filter_upwards [hwD] with x hx
    rw [hx]
  refine ⟨hi.congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  simpa using he

private theorem trialCap_eLpNorm_two_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g f : X → ℝ} (hg : MemLp g 2 ν) (hf : MemLp f 2 ν)
    (h : ∫ x, g x ^ 2 ∂ν ≤ 4 * ∫ x, f x ^ 2 ∂ν) : eLpNorm g 2 ν ≤ 2 * eLpNorm f 2 ν := by
  have hnorm : ∀ u : X → ℝ, MemLp u 2 ν →
      eLpNorm u 2 ν = ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2 ∂ν)) := by
    intro u hu
    rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
  rw [hnorm g hg, hnorm f hf, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- **`e.upd.trialenergy`** (Section 11). For a zero-data solution of
`∇·(A∇φ + F) = 0` on `B`, with `A` coercive with constant `1/2` on `G` and `F = 0` off `G`,
`‖1_G ∇φ‖_{L²(B)} ≤ 2 ‖F‖_{L²(B)}`. -/
theorem trialCap_energy_bound (hB : IsOpen B) (hμ : 0 ≤ μ) (hA : IsBoundedCoercive A B μ M)
    (hF : MemVectorL2On B F)
    (hsol : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ)
    (hG : MeasurableSet G)
    (hfloor : ∀ᵐ x ∂volume.restrict B, x ∈ G → ∀ v : Vec d,
      1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (A x) v))
    (hFz : ∀ᵐ x ∂volume.restrict B, x ∉ G → F x = 0) :
    vecLpNorm 2 B (vecIndicator G dφ) ≤ 2 * vecLpNorm 2 B F := by
  classical
  obtain ⟨w, -, hwD, hweak⟩ := trialCap_h10_rep hB hsol
  let Dw := w.toH1Function.grad
  let g := fun x => vecEuclideanNorm (vecIndicator G Dw x)
  let f := fun x => vecEuclideanNorm (F x)
  have hf : MemLp f 2 (volume.restrict B) :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn B 2 F from hF)
  have hGD : MemVectorL2On B (vecIndicator G Dw) := by
    intro i
    have he : (fun x => vecIndicator G Dw x i) = G.indicator (fun x => Dw x i) := by
      funext x
      by_cases hx : x ∈ G
      · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [he]
    exact (w.toH1Function.gradMemL2 i).indicator hG
  have hg : MemLp g 2 (volume.restrict B) :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn B 2 (vecIndicator G Dw) from hGD)
  have hflux := integrableOn_flux hA w.toH1Function w
  have hforce := integrableOn_vecDot_of_memVectorL2On hF w.toH1Function.gradMemL2
  have hsum : (∫ x in B, vecDot (matVecMul (A x) (Dw x)) (Dw x)) +
      ∫ x in B, vecDot (F x) (Dw x) = 0 := by
    rw [← integral_add hflux hforce]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (hweak w).2
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hg2 : Integrable (fun x => g x ^ 2) (volume.restrict B) := hg.integrable_sq
  have hf2 : Integrable (fun x => f x ^ 2) (volume.restrict B) := hf.integrable_sq
  have hlow : (∫ x in B, 1 / 2 * g x ^ 2) ≤
      ∫ x in B, vecDot (matVecMul (A x) (Dw x)) (Dw x) := by
    refine integral_mono_ae (hg2.const_mul _) hflux ?_
    filter_upwards [hfloor, hA.coercive] with x hx hc
    change 1 / 2 * g x ^ 2 ≤ vecDot (matVecMul (A x) (Dw x)) (Dw x)
    rw [vecDot_comm]
    by_cases hxG : x ∈ G
    · have he : g x = vecEuclideanNorm (Dw x) := by
        simp only [g, vecIndicator, ite_eq_left hxG]
      rw [he, vecEuclideanNorm_sq]
      exact hx hxG _
    · have he : g x = 0 := by
        simp only [g, vecIndicator, ite_eq_right hxG, vecEuclideanNorm_eq_zero_iff]
      rw [he, zero_pow two_ne_zero, mul_zero]
      exact (mul_nonneg hμ (vecNormSq_nonneg _)).trans (hc _)
  have hupp : (∫ x in B, -vecDot (F x) (Dw x)) ≤ ∫ x in B, (f x ^ 2 + 1 / 4 * g x ^ 2) := by
    refine integral_mono_ae hforce.neg (hf2.add (hg2.const_mul _)) ?_
    filter_upwards [hFz] with x hx
    change -vecDot (F x) (Dw x) ≤ f x ^ 2 + 1 / 4 * g x ^ 2
    by_cases hxG : x ∈ G
    · have he : g x = vecEuclideanNorm (Dw x) := by
        simp only [g, vecIndicator, ite_eq_left hxG]
      have h := (neg_le_abs _).trans (abs_vecDot_le_vecEuclideanNorm_mul (F x) (Dw x))
      rw [← he] at h
      change -vecDot (F x) (Dw x) ≤ f x * g x at h
      have hs := sq_nonneg (f x - g x / 2)
      linarith only [h, hs]
    · rw [hx hxG]
      have h0 : vecDot (0 : Vec d) (Dw x) = 0 := by
        simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [h0, neg_zero]
      positivity
  rw [integral_const_mul] at hlow
  rw [integral_neg, integral_add hf2 (hg2.const_mul _), integral_const_mul] at hupp
  have henergy : ∫ x in B, g x ^ 2 ≤ 4 * ∫ x in B, f x ^ 2 := by
    linarith only [hsum, hlow, hupp]
  have hae : (fun x => vecEuclideanNorm (vecIndicator G dφ x)) =ᵐ[volume.restrict B] g := by
    filter_upwards [hwD] with x hx
    simp only [g, Dw, vecIndicator, hx]
  unfold vecLpNorm
  rw [eLpNorm_congr_ae hae]
  exact trialCap_eLpNorm_two_le hg hf henergy

end IsotropicDrift.Construction

end
