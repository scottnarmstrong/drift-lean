/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentInterpolation

/-!
# Linearity of the reflected component values

Section 4 of an earlier version. Both the fitted first-order cell coefficients
and their locally finite interpolation are linear in the datum.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

/-- Whitney interpolation commutes with subtracting coefficient families. -/
theorem whitneyInterpolate_sub {d : ℕ} {E : Set (Vec d)} (W : WhitneyCover E 4)
    (hE : IsOpen E) (hne : Eᶜ.Nonempty) (a b : W.ι → ℝ) {x : Vec d} (hx : x ∈ E) :
    whitneyInterpolate W (a - b) x = whitneyInterpolate W a x - whitneyInterpolate W b x := by
  obtain ⟨S, _, _, hS⟩ := exists_finite_whitney_tents_near W hE hne hx
  have hδ := (hE.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hz (j : W.ι) (hj : j ∉ S) : whitneyWeight W j x = 0 := by
    rw [whitneyWeight, hS j hj x (mem_ball_self (half_pos hδ)), zero_div]
  have hf (c : W.ι → ℝ) : whitneyInterpolate W c x = ∑ j ∈ S, whitneyWeight W j x * c j :=
    tsum_eq_sum (L := .unconditional _) (fun j hj => by rw [hz j hj, zero_mul])
  rw [hf, hf, hf]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The reflected component formula commutes with subtraction of integrable data. -/
theorem reflectedExtend_sub {d : ℕ} {V : Set (Vec d)} (WI : WhitneyCover V 4)
    (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ) (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)
    (hne : V.Nonempty) {u v : Vec d → ℝ} (hu : IntegrableOn u V) (hv : IntegrableOn v V) :
    reflectedExtend WI WE b R (u - v) =
      reflectedExtend WI WE b R u - reflectedExtend WI WE b R v := by
  have hc : reflectedCoefficient WI WE b R (u - v) =
      reflectedCoefficient WI WE b R u - reflectedCoefficient WI WE b R v := by
    funext i
    by_cases hi : 24 * WE.side i ≤ b
    · have hQ : WI.cube (R ⟨i, hi⟩) ⊆ V := WI.cube_subset (by norm_num) _
      simp only [Pi.sub_apply, reflectedCoefficient, dite_eq_left hi, integralAverage]
      rw [integral_sub (hu.mono_set hQ) (hv.mono_set hQ), mul_sub]
    · simp only [Pi.sub_apply, reflectedCoefficient, dite_eq_right hi, sub_zero]
  funext x
  by_cases hx : x ∈ closure V
  · simp only [reflectedExtend, ite_eq_left hx, Pi.sub_apply]
  · have hne' : ((closure V)ᶜ)ᶜ.Nonempty := by rw [compl_compl]; exact hne.closure
    simp only [reflectedExtend, ite_eq_right hx, Pi.sub_apply, hc]
    exact whitneyInterpolate_sub WE isClosed_closure.isOpen_compl hne' _ _ hx

/-- Scalar multiplication commutes with the reflected interpolation. -/
theorem reflectedExtend_smul {d : ℕ} {V : Set (Vec d)} (WI : WhitneyCover V 4)
    (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ) (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)
    (c : ℝ) (u : Vec d → ℝ) :
    reflectedExtend WI WE b R (c • u) = c • reflectedExtend WI WE b R u := by
  have hc : reflectedCoefficient WI WE b R (c • u) = c • reflectedCoefficient WI WE b R u := by
    funext i
    by_cases hi : 24 * WE.side i ≤ b
    · simp only [reflectedCoefficient, dite_eq_left hi, integralAverage, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]
      ring
    · simp only [reflectedCoefficient, dite_eq_right hi, Pi.smul_apply, smul_eq_mul, mul_zero]
  funext x
  by_cases hx : x ∈ closure V
  · simp only [reflectedExtend, ite_eq_left hx, Pi.smul_apply]
  · simp only [reflectedExtend, ite_eq_right hx, hc, Pi.smul_apply, smul_eq_mul, whitneyInterpolate]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    ring

/-- Addition of integrable data commutes with the reflected interpolation. -/
theorem reflectedExtend_add {d : ℕ} {V : Set (Vec d)} (WI : WhitneyCover V 4)
    (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ) (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)
    (hne : V.Nonempty) {u v : Vec d → ℝ} (hu : IntegrableOn u V) (hv : IntegrableOn v V) :
    reflectedExtend WI WE b R (u + v) =
      reflectedExtend WI WE b R u + reflectedExtend WI WE b R v := by
  have h := reflectedExtend_sub WI WE b R hne (hu.add hv) hv
  rw [add_sub_cancel_right] at h
  exact eq_add_of_sub_eq h.symm

end IsotropicDrift.Foundations.Extension
