/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelSize
public import IsotropicDrift.Foundations.DeRham.KernelCancellation
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Integrable remainders of the differentiated ray kernel

After removing the highest-degree displacement term, the remaining
polynomial weight and the extra displacement in the base-point term
both give the order-one spatial majorant in the skew-potential construction.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The lower-order weight left after extracting the leading ray
coefficient at times above one. -/
@[expose] noncomputable def lowerRayWeight (d : ℕ) (v : ℝ) : ℝ :=
  v * (1 + v) ^ (d - 2) - (if 1 < v then v ^ (d - 1) else 0)

/-- The polynomial remainder has one fewer power of large ray time. -/
theorem abs_lowerRayWeight_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    |lowerRayWeight d v| ≤ ((d : ℝ) + 1) * (1 + v) ^ (d - 2) := by
  let n := d - 2
  have hdn : d - 1 = n + 1 := by dsimp only [n]; omega
  by_cases h : 1 < v
  · simp only [lowerRayWeight, h, ite_true]
    rw [hdn, pow_succ', ← mul_sub, abs_mul, abs_of_nonneg hv]
    have hdiff := abs_pow_sub_pow_le (a := (1 + v : ℝ)) (b := v) (n := n)
    rw [show 1 + v - v = 1 by ring, abs_one, one_mul,
      abs_of_nonneg (show 0 ≤ 1 + v by positivity), abs_of_nonneg hv,
      max_eq_left (show v ≤ 1 + v by linarith)] at hdiff
    refine (mul_le_mul_of_nonneg_left hdiff hv).trans ?_
    have hp : v * ((n : ℝ) * (1 + v) ^ (n - 1)) ≤ (n : ℝ) * (1 + v) ^ n := by
      cases n with
      | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, le_refl]
      | succ n =>
          rw [Nat.succ_sub_one, pow_succ', mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
    have hn : (n : ℝ) ≤ (d : ℝ) + 1 := by
      have hh : n ≤ d := Nat.sub_le _ _
      exact (by exact_mod_cast hh : (n : ℝ) ≤ d).trans (by linarith)
    calc
      _ ≤ (n : ℝ) * (1 + v) ^ n := hp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  · simp only [lowerRayWeight, h, ite_false, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((le_of_not_gt h).trans (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      (by positivity)

/-- A finite ray integral with a profile of prescribed observation point
and support in the averaging variable. -/
@[expose] noncomputable def truncatedProfileKernel {d : ℕ} (V : ℝ) (a : ℝ → ℝ)
    (g : Vec d → Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ v in Ioc 0 V, a v * g x (x + v • (x - z))

/-- The power of the ray weight controls the integral of the absolute ray
profile over any subset of positive times. -/
theorem integral_abs_rayProfile_le {d e : ℕ} {R A M : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hSpos : S ⊆ Ioi 0)
    {a : ℝ → ℝ} {g : Vec d → Vec d → ℝ}
    {x z c : Vec d} (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z)
    (hg₀ : Function.support (g x) ⊆ euclideanBall c R) (hg : ∀ y, |g x y| ≤ M)
    (ha : ∀ v, 0 < v → |a v| ≤ A * (v ^ e * (1 + v) ^ (d - 2))) :
    (∫ v in S, |a v * g x (x + v • (x - z))|) ≤
      A * M * (2 * R) ^ (e + 1) * (4 * R) ^ (d - 2) /
        vecEuclideanNorm (x - z) ^ (e + 1 + (d - 2)) := by
  let ρ := vecEuclideanNorm (x - z)
  have hρ : 0 < ρ := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let L := 2 * R / ρ
  have hL : 0 < L := div_pos (by positivity) hρ
  let f : ℝ → ℝ := fun v => a v * g x (x + v • (x - z))
  let b := A * (L ^ e * (1 + L) ^ (d - 2)) * M
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hcut : ∀ v ∈ S, |f v| ≤ (Ioc 0 L).indicator (fun _ => b) v := by
    intro v hv
    have hvpos : 0 < v := hSpos hv
    by_cases h : v ≤ L
    · have hv₀ : 0 ≤ v := hvpos.le
      rw [indicator_of_mem (show v ∈ Ioc 0 L from ⟨hvpos, h⟩)]
      change |a v * g x (x + v • (x - z))| ≤ b
      rw [abs_mul]
      exact mul_le_mul ((ha v hvpos).trans (by
        refine mul_le_mul_of_nonneg_left ?_ hA
        exact mul_le_mul (pow_le_pow_left₀ hvpos.le h _)
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)))
        (hg _) (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem (fun hv' => h hv'.2)]
      dsimp only [f]
      rw [ray_density_zero_of_lt hR hx hg₀ hne (lt_of_not_ge h), mul_zero, abs_zero]
  have hconst : IntegrableOn (fun _ : ℝ => b) (Ioc 0 L) := integrable_const b
  have hInt : Integrable ((Ioc 0 L).indicator (fun _ : ℝ => b)) :=
    hconst.integrable_indicator measurableSet_Ioc
  have hsz : (∫ v in S, |f v|) ≤ b * L := by
    calc
      _ ≤ ∫ v in S, (Ioc 0 L).indicator (fun _ => b) v :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hInt.integrableOn
          ((ae_restrict_mem hS).mono hcut)
      _ ≤ ∫ v : ℝ, (Ioc 0 L).indicator (fun _ => b) v :=
        setIntegral_le_integral hInt (ae_of_all _ (indicator_nonneg fun _ _ => hb))
      _ = _ := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc]
        simp only [sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_comm]
  have hρR := vecEuclideanNorm_sub_le_ball_diameter hR hx hz
  have h₂ : 1 + L ≤ 4 * R / ρ := by
    apply (le_div_iff₀ hρ).2
    dsimp only [L]
    rw [add_mul, div_mul_cancel₀ _ hρ.ne', one_mul]
    linarith only [hρR]
  refine hsz.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)) hA) hM)
    hL.le).trans_eq ?_)
  dsimp only [L, ρ]
  rw [pow_succ, div_pow, div_pow, pow_add]
  field_simp [hρ.ne']
  ring

/-- The power of the ray weight determines the spatial size. Extra powers
of displacement in the integrand can be multiplied into this bound. -/
theorem abs_truncatedProfileKernel_le {d e : ℕ} {V R A M : ℝ}
    {a : ℝ → ℝ} {g : Vec d → Vec d → ℝ}
    {x z c : Vec d} (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z)
    (hg₀ : Function.support (g x) ⊆ euclideanBall c R) (hg : ∀ y, |g x y| ≤ M)
    (ha : ∀ v, 0 < v → |a v| ≤ A * (v ^ e * (1 + v) ^ (d - 2))) :
    |truncatedProfileKernel V a g x z| ≤
      A * M * (2 * R) ^ (e + 1) * (4 * R) ^ (d - 2) /
        vecEuclideanNorm (x - z) ^ (e + 1 + (d - 2)) :=
  abs_integral_le_integral_abs.trans
    (integral_abs_rayProfile_le measurableSet_Ioc (fun _ hv => hv.1) hR hA hM hx hz hne hg₀ hg ha)

end IsotropicDrift.Foundations.DeRham
