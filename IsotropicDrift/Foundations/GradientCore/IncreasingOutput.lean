/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.GradientOutput
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.GradientCore.LocalDirichlet

/-! # Recovering the normalized gradient after the stage iteration -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem output_stage_factor_le (d n L : ℕ) :
    max 1 (ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ (L * (n + 10) ^ 2))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((L + d : ℕ) : ℝ) * ((n : ℝ) + 10) ^ 2)) := by
  let e := (n + 10) ^ 2
  have he : 1 ≤ e := one_le_pow₀ (by omega)
  have hle : d + L * e ≤ (L + d) * e := by
    rw [Nat.add_mul]
    have h := Nat.mul_le_mul_left d he
    simp only [Nat.mul_one] at h
    omega
  have hEq : (((L + d : ℕ) : ℝ) * ((n : ℝ) + 10) ^ 2) = (((L + d) * e : ℕ) : ℝ) := by
    dsimp only [e]
    push_cast
    rfl
  rw [hEq, Real.rpow_natCast]
  apply max_le
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  · rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by norm_num) hle)

/-- The final normalized estimate in Section 8,
from the integral bound on the increasing-pair exterior. -/
theorem increasing_pair_output (hd : 3 ≤ d) (y : Vec d) {R : ℝ} (hR : 0 < R)
    {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (n L : ℕ) (u : H1Function (eBall y (2 * R))) (H : Vec d → ℝ)
    (hH : MemLp H (2 * (d : ℝ≥0∞)) (volume.restrict (eBall y (2 * R)))) :
    let P := eBall y (2 * R)
    let f := vecIndicator (P \ U) u.grad
    (∫⁻ x in eBall y R \ V, ENNReal.ofReal (vecNormSq (f x)) ^ d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (L * (n + 10) ^ 2)) *
        (volume (eBall y R) * ballEnergy f y (2 * R) ^ d + ∫⁻ x in P, ENNReal.ofReal (H x ^ (2 * d))) →
    VecMemLp (2 * (d : ℝ≥0∞)) (eBall y R) (vecIndicator Vᶜ u.grad) ∧
    vecAvgLpNorm (2 * (d : ℝ≥0∞)) (eBall y R) (vecIndicator Vᶜ u.grad) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((L + d : ℕ) : ℝ) * ((n : ℝ) + 10) ^ 2)) *
        (vecAvgLpNorm 2 P (vecIndicator Uᶜ u.grad) + avgLpNorm (2 * (d : ℝ≥0∞)) P H) := by
  dsimp only
  intro hmass
  let P := eBall y (2 * R)
  let B := eBall y R
  let f := vecIndicator (P \ U) u.grad
  let p := vecIndicator Uᶜ u.grad
  let g := vecIndicator Vᶜ u.grad
  let C := ENNReal.ofReal ((2 : ℝ) ^ (L * (n + 10) ^ 2))
  have hd₀ : 0 < d := by omega
  have hBP : B ⊆ P := fun x hx => (show vecEuclideanNorm (x - y) < R from hx).trans_le
    (by linarith only [hR])
  have hp := vecIndicator_memVectorL2 hU.compl u.gradMemL2
  have hg : MemVectorL2On B g := vecIndicator_memVectorL2 hV.compl
    (fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono hBP le_rfl))
  have hfp (x : Vec d) (hx : x ∈ P) : f x = p x := by
    classical
    by_cases hUx : x ∈ Uᶜ
    · simp only [f, p, vecIndicator, ite_eq_left hUx, ite_eq_left (show x ∈ P \ U from ⟨hx, hUx⟩)]
    · simp only [f, p, vecIndicator, ite_eq_right hUx, ite_eq_right (show x ∉ P \ U from fun h => hUx h.2)]
  have hE : ballEnergy f y (2 * R) = ballEnergy p y (2 * R) := by
    unfold ballEnergy
    congr 1
    apply setLIntegral_congr_fun (isOpen_eBall y (2 * R)).measurableSet
    intro x hx
    change ENNReal.ofReal (vecNormSq (f x)) = _
    rw [hfp x hx]
  have hfg (x : Vec d) (hx : x ∈ B) :
      ENNReal.ofReal (vecNormSq (g x)) ^ d =
        Vᶜ.indicator (fun w => ENNReal.ofReal (vecNormSq (f w)) ^ d) x := by
    classical
    by_cases hVx : x ∈ Vᶜ
    · have hxU : x ∉ U := fun hu => hVx (hUV hu)
      simp only [g, f, vecIndicator, ite_eq_left hVx, ite_eq_left (show x ∈ P \ U from ⟨hBP hx, hxU⟩),
        indicator_of_mem hVx]
    · rw [indicator_of_notMem hVx]
      dsimp only [g]
      rw [vecIndicator, ite_eq_right hVx, show vecNormSq (0 : Vec d) = 0 by simp [vecNormSq_eq_sum_sq],
        ENNReal.ofReal_zero, zero_pow hd₀.ne']
  have hmass' : (∫⁻ x in B, ENNReal.ofReal (vecNormSq (g x)) ^ d) ≤
      C * (volume P * ballEnergy p y (2 * R) ^ d + ∫⁻ x in P, ENNReal.ofReal (H x ^ (2 * d))) := by
    calc
      _ = ∫⁻ x in B, Vᶜ.indicator (fun w => ENNReal.ofReal (vecNormSq (f w)) ^ d) x :=
        setLIntegral_congr_fun (isOpen_eBall y R).measurableSet hfg
      _ = ∫⁻ x in B \ V, ENNReal.ofReal (vecNormSq (f x)) ^ d := by
        rw [lintegral_indicator hV.compl, Measure.restrict_restrict hV.compl,
          inter_comm Vᶜ B, ← sdiff_eq]
      _ ≤ _ := by
        rw [hE] at hmass
        exact hmass.trans (mul_le_mul_right (add_le_add_left
          (mul_le_mul_left (measure_mono hBP) _) _) _)
  obtain ⟨hm, hn⟩ := normalized_gradient_norm_of_moment hd₀ y hR C ENNReal.ofReal_ne_top g p H
    (aemeasurable_pi_iff.2 fun i => (hg i).aemeasurable).aestronglyMeasurable hp hH hmass'
  exact ⟨hm, hn.trans (mul_le_mul_left (output_stage_factor_le d n L) _)⟩

end IsotropicDrift.Foundations.GradientCore

end
