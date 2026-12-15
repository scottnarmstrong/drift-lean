/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.EnergyScale
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.GoodLambda.VitaliReduction
import IsotropicDrift.Foundations.GradientCore.DirichletSplit
import IsotropicDrift.Foundations.GradientCore.ForcingMaximal
import PDEFoundation.Sobolev.H1.MeanEnergyTriangle

/-! # The local Dirichlet decomposition and its initial energy -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- Restrict a square-integrable vector field to a measurable sampling region. -/
theorem vecIndicator_memVectorL2 {U Z : Set (Vec d)} (hZ : MeasurableSet Z)
    {p : Vec d → Vec d} (hp : MemVectorL2On U p) :
    MemVectorL2On U (vecIndicator Z p) := by
  intro i
  convert (hp i).indicator hZ using 1
  ext x
  classical
  by_cases hx : x ∈ Z
  · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
  · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx]
    rfl

private theorem vecIndicator_add_on (Z : Set (Vec d)) {p q v : Vec d → Vec d}
    (h : ∀ x, p x = q x + v x) (x : Vec d) :
    vecIndicator Z p x = vecIndicator Z q x + vecIndicator Z v x := by
  classical
  by_cases hx : x ∈ Z
  · simp only [vecIndicator, ite_eq_left hx, h x]
  · simp only [vecIndicator, ite_eq_right hx, add_zero]

private theorem sqrt_energy_eq_mean {x : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hf : MemVectorL2On (eBall x r) f) :
    Real.sqrt (ballEnergy f x r).toReal =
      Real.sqrt (integralAverage (eBall x r) (fun y => vecNormSq (f y))) := by
  have hi : IntegrableOn (fun y => vecNormSq (f y)) (eBall x r) := by
    simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using
      hf.memLp_vecEuclideanNorm.integrable_sq
  rw [ballEnergy_eq_ofReal_average hr hi, ENNReal.toReal_ofReal]
  rw [integralAverage]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => vecNormSq_nonneg _)

private theorem sqrt_energy_bound {Q lam : ℝ≥0∞} {c : ℝ}
    (hlamTop : lam ≠ ⊤) (hc : 0 ≤ c) (h : Q ≤ ENNReal.ofReal c * lam) :
    Real.sqrt Q.toReal ≤ Real.sqrt c * Real.sqrt lam.toReal := by
  have hq := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlamTop) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hq
  rw [← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hq

/-- The decomposition and initial bounds of Section 8.
The ball of radius 16r is B-sharp and the set Z samples the gradients.
The bound for the homogeneous part is 2^(d/2+1) times the square root
of the lower level. -/
theorem exists_local_dirichlet_with_energy (hd : 3 ≤ d)
    {U Z K : Set (Vec d)} (hU : IsOpen U) (hZ : MeasurableSet Z)
    {z : Vec d} {r : ℝ} (hr : 0 < r) (hsub : eBall z (16 * r) ⊆ U)
    {a : Vec d → Mat d} {F : Vec d → Vec d} {cEff : ℝ}
    (ha : IsNearIdentityOff cEff (eBall z (16 * r)) K a)
    (hF : VecMemLp 2 (eBall z (16 * r)) F)
    (hσ : ∀ᵐ x ∂volume.restrict (eBall z (16 * r)), x ∈ Z → ∀ v,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (u : H1Function U) (hu : ∀ φ : H10Function U, ∫ x in U,
      vecDot (matVecMul (a x) (u.grad x) + F x) (φ.grad x) = 0)
    {lam : ℝ≥0∞} (hlam : lam ≠ ⊤) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hstart : ballEnergy (vecIndicator Z u.grad) z (16 * r) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * lam)
    (hM : forcingMaximal U (sourceSize a F) z ≤ ENNReal.ofReal γ * lam) :
    ∃ h : H1Function (eBall z (16 * r)), ∃ w : H10Function (eBall z (16 * r)),
      (∀ x, vecIndicator Z u.grad x = vecIndicator Z h.grad x + vecIndicator Z w.grad x) ∧
      (∀ φ : H10Function (eBall z (16 * r)), ∫ x in eBall z (16 * r),
        vecDot (matVecMul (a x) (h.grad x)) (φ.grad x) = 0) ∧
      ballEnergy (vecIndicator Z w.grad) z (16 * r) ≤ ENNReal.ofReal (2 * γ) * lam ∧
      Real.sqrt (ballEnergy (vecIndicator Z h.grad) z (16 * r)).toReal ≤
        (2 * Real.sqrt ((2 : ℝ) ^ d)) * Real.sqrt lam.toReal := by
  let V := eBall z (16 * r)
  have hr' : 0 < 16 * r := by positivity
  have hV := isOpen_eBall z (16 * r)
  have hVB : Bornology.IsBounded V := by
    dsimp only [V]
    rw [eBall_eq_roundBall z hr']
    exact Metric.isBounded_ball.subset (euclideanBall_subset_supBall hr')
  obtain ⟨h, w, hsplit, hw, hh⟩ := exists_dirichlet_split hd hU hV hVB hsub ha hF u hu
  have hW := (dirichlet_correction_ballEnergy_le_maximal U Z K hZ z hr' hsub a F ha hF hσ w hw).trans
    (mul_le_mul_right hM (2 : ℝ≥0∞))
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)] at hW
  have huL : MemVectorL2On V (vecIndicator Z u.grad) := vecIndicator_memVectorL2 hZ
    (fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono hsub le_rfl))
  have hwL := vecIndicator_memVectorL2 hZ w.toH1Function.gradMemL2
  have hhL := vecIndicator_memVectorL2 hZ h.gradMemL2
  have hs (x : Vec d) := vecIndicator_add_on Z hsplit x
  refine ⟨h, w, hs, hh, hW, ?_⟩
  have hneg : MemVectorL2On V (fun x => -vecIndicator Z w.grad x) := fun i => (hwL i).neg
  have htri := sqrt_integralAverage_vecNormSq_add_le huL hneg
  have hsub (x : Vec d) : vecIndicator Z u.grad x + -vecIndicator Z w.grad x = vecIndicator Z h.grad x := by
    rw [hs]
    abel
  simp_rw [hsub, vecNormSq_neg] at htri
  rw [← sqrt_energy_eq_mean hr' hhL, ← sqrt_energy_eq_mean hr' huL, ← sqrt_energy_eq_mean hr' hwL] at htri
  have hC : 2 * γ ≤ (2 : ℝ) ^ d := by
    have h₂ : (2 : ℝ) ≤ 2 ^ d := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ d by omega)
    exact (by linarith only [hγ₁] : 2 * γ ≤ 2).trans h₂
  have hu' := sqrt_energy_bound hlam (by positivity : (0 : ℝ) ≤ 2 ^ d) hstart
  have hw' := (sqrt_energy_bound hlam (mul_nonneg (by norm_num) hγ) hW).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg _))
  exact htri.trans ((add_le_add hu' hw').trans_eq (by ring))

end IsotropicDrift.Foundations.GradientCore

end
