/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.TestFunctions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Removing the caps in the power recurrence

The passage to the limit in Section 9.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem testZ_sq_of_le_cap {h N t : ℝ} (hh : 0 < h) (hcap : h ≤ N) :
    testZ t N h ^ 2 = h ^ t := by
  have he : testZ t N h = h ^ (t / 2) := by
    rw [testZ]
    split_ifs
    · rfl
    · rw [min_eq_left hcap]
      conv_rhs => rw [show t / 2 = 1 + (t - 2) / 2 by ring, Real.rpow_add hh, Real.rpow_one]
  rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  congr 1
  push_cast
  ring

private theorem capped_sq_dom {a h N t : ℝ} (ha : 0 < a) (hah : a ≤ h) (hN : a ≤ N) (ht : 1 < t) :
    testZ t N h ^ 2 ≤ h ^ t + a ^ (t - 2) * h ^ 2 := by
  have hh : 0 < h := ha.trans_le hah
  have hnn := Real.rpow_nonneg ha.le (t - 2)
  by_cases hcap : h ≤ N
  · rw [testZ_sq_of_le_cap hh hcap]
    exact le_add_of_nonneg_right (mul_nonneg hnn (sq_nonneg _))
  rw [testZ, ite_eq_right (not_lt_of_ge ht.le), min_eq_right (le_of_not_ge hcap), mul_pow]
  have he : (N ^ ((t - 2) / 2)) ^ 2 = N ^ (t - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha.trans_le hN).le]
    congr 1
    push_cast
    ring
  rw [he]
  by_cases ht₂ : 2 ≤ t
  · have hmono : N ^ (t - 2) ≤ h ^ (t - 2) :=
      Real.rpow_le_rpow (ha.trans_le hN).le (le_of_not_ge hcap) (sub_nonneg.mpr ht₂)
    calc
      _ ≤ h ^ 2 * h ^ (t - 2) := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ = h ^ t := by rw [← Real.rpow_two h, ← Real.rpow_add hh, show 2 + (t - 2) = t by ring]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hnn (sq_nonneg _))
  · have hmono : N ^ (t - 2) ≤ a ^ (t - 2) :=
      Real.rpow_le_rpow_of_nonpos ha hN (sub_nonpos.mpr (le_of_not_ge ht₂))
    calc
      _ ≤ h ^ 2 * a ^ (t - 2) := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_left (Real.rpow_nonneg hh.le _)

/-- Fatou on the inner domain and dominated convergence on the outer
domain give the uncapped inequality in Section 9. -/
theorem power_recurrence_of_capped {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {a t κ : ℝ} (ha : 0 < a) (ht : 1 < t) (hκ : 0 < κ) {h : X → ℝ}
    (hμ : AEMeasurable h μ) (hν : AEMeasurable h ν)
    (hfloorμ : ∀ᵐ x ∂μ, a ≤ h x) (hfloorν : ∀ᵐ x ∂ν, a ≤ h x)
    (h₂ : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂ν) ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ 0) (hCfin : C ≠ ⊤)
    (hcap : ∀ N : ℝ, a < N →
      (∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ^ κ ∂μ) ^ (1 / κ) ≤
        C * ∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ∂ν) :
    (∫⁻ x, ENNReal.ofReal (h x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤ C * ∫⁻ x, ENNReal.ofReal (h x ^ t) ∂ν := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal (h x ^ t) ∂ν) = ⊤
  · rw [htop, ENNReal.mul_top hC]
    exact le_top
  let N (n : ℕ) := a + 1 + (n : ℝ)
  let Z (n : ℕ) (x : X) := ENNReal.ofReal (testZ t (N n) (h x) ^ 2)
  let w (x : X) := ENNReal.ofReal (h x ^ t)
  have hN (n : ℕ) : a < N n := by dsimp only [N]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hZmeas {ρ : Measure X} (hh : AEMeasurable h ρ) (n : ℕ) :
      AEMeasurable (Z n) ρ := by
    unfold Z testZ
    simp only [ite_eq_right (not_lt_of_ge ht.le)]
    exact (hh.mul ((hh.min aemeasurable_const).pow_const _)).pow_const _ |>.ennreal_ofReal
  have hl (x : X) (hx : a ≤ h x) : (fun n => Z n x) =ᶠ[atTop] fun _ => w x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (h x - a)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hkn : (n : ℝ) ≤ k := by exact_mod_cast hk
    have hk' : h x ≤ N k := by dsimp only [N]; linarith only [hn, hkn]
    exact congrArg ENNReal.ofReal (testZ_sq_of_le_cap (ha.trans_le hx) hk')
  have hdom : ∀ n, Z n ≤ᵐ[ν] (fun x => w x +
      ENNReal.ofReal (a ^ (t - 2)) * ENNReal.ofReal (h x ^ 2)) := by
    intro n
    filter_upwards [hfloorν] with x hx
    have hpos := ha.trans_le hx
    apply (ENNReal.ofReal_le_ofReal (capped_sq_dom ha hx (hN n).le ht)).trans_eq
    rw [ENNReal.ofReal_add (Real.rpow_nonneg hpos.le _) (mul_nonneg (Real.rpow_nonneg ha.le _) (sq_nonneg _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  have hdomfin : (∫⁻ x, w x + ENNReal.ofReal (a ^ (t - 2)) * ENNReal.ofReal (h x ^ 2) ∂ν) ≠ ⊤ := by
    have hmeas := (hν.pow_const (2 : ℕ)).ennreal_ofReal
    rw [lintegral_add_left' (hν.pow_const t).ennreal_ofReal, lintegral_const_mul'' _ hmeas]
    exact ENNReal.add_ne_top.mpr ⟨htop, ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂⟩
  have hlim := tendsto_lintegral_of_dominated_convergence' _ (hZmeas hν) hdom hdomfin
    (hfloorν.mono fun x hx => tendsto_const_nhds.congr' (hl x hx).symm)
  have hright := ENNReal.Tendsto.const_mul (a := C) hlim (.inr hCfin)
  have hrightPow := (ENNReal.continuous_rpow_const (y := κ)).continuousAt.tendsto.comp hright
  have hfatou : (∫⁻ x, ENNReal.ofReal (h x ^ (κ * t)) ∂μ) ≤
      liminf (fun n => ∫⁻ x, (Z n x) ^ κ ∂μ) atTop := by
    refine le_trans ?_ (lintegral_liminf_le' fun n => (hZmeas hμ n).pow_const κ)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hfloorμ] with x hx
    have hpos := ha.trans_le hx
    have hh : Tendsto (fun n => (Z n x) ^ κ) atTop (𝓝 (w x ^ κ)) :=
      tendsto_const_nhds.congr' ((hl x hx).mono fun _ hn => (congrArg (fun a : ℝ≥0∞ => a ^ κ) hn).symm)
    rw [hh.liminf_eq, show w x = ENNReal.ofReal (h x ^ t) by rfl,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _) hκ.le, ← Real.rpow_mul hpos.le, mul_comm t κ]
  have hpre (n : ℕ) : (∫⁻ x, (Z n x) ^ κ ∂μ) ≤ (C * ∫⁻ x, Z n x ∂ν) ^ κ := by
    have hb := ENNReal.rpow_le_rpow (hcap (N n) (hN n)) hκ.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hκ.ne', ENNReal.rpow_one] at hb
  have hb := hfatou.trans ((liminf_le_liminf (Eventually.of_forall hpre)).trans_eq hrightPow.liminf_eq)
  have hend := ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / κ)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hκ.ne', ENNReal.rpow_one] at hend

end IsotropicDrift.Foundations.HarnackCore

end
