/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The density increment on and off a rare event

The Hölder step in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_indicator_le {f : Ω → ℝ} {W : Set Ω} (hW : MeasurableSet W)
    {p q : ℝ≥0∞} (hpq : p ≤ q) (hf : MemLp f q P) :
    eLpNorm (W.indicator f) p P ≤ eLpNorm f q P * P W ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hW]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.aestronglyMeasurable.restrict
    (μ := P.restrict W)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  exact h.trans (mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _)

private theorem lpNorm_increment {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    {W : Set Ω} (hW : MeasurableSet W)
    {F A B : Ω → ℝ} (hF : AEStronglyMeasurable F P)
    (hA : MemLp A (2 * q) P) (hB : MemLp B (2 * q) P)
    (hAmom : lpNorm A (2 * q) P ≤ 5) (hBmom : lpNorm B (2 * q) P ≤ 5)
    {a : ℝ} (ha : 0 ≤ a)
    (hoff : ∀ ω ∉ W, ‖F ω‖ ≤ 3 * a * ‖A ω‖)
    (hon : ∀ ω ∈ W, ‖F ω‖ ≤ ‖A ω‖ + ‖B ω‖) :
    MemLp F q P ∧ lpNorm F q P ≤ 15 * a + 10 * (P.real W) ^ (1 / (2 * q.toReal)) := by
  have hq2 : q ≤ 2 * q := by
    simpa only [one_mul] using mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) q
  have heq : 1 / q.toReal - 1 / (2 * q).toReal = 1 / (2 * q.toReal) := by
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le hq).ne' hqtop
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [ENNReal.toReal_mul, htwo]
    field_simp
    ring
  let G := Wᶜ.indicator ((3 * a) • fun ω => ‖A ω‖)
  let H := W.indicator ((fun ω => ‖A ω‖) + fun ω => ‖B ω‖)
  have hG : MemLp G q P := ((hA.norm.const_smul _).mono_exponent hq2).indicator hW.compl
  have hAB : MemLp ((fun ω => ‖A ω‖) + fun ω => ‖B ω‖) (2 * q) P := hA.norm.add hB.norm
  have hH : MemLp H q P := (hAB.mono_exponent hq2).indicator hW
  have hdom ω : ‖F ω‖ ≤ (G + H) ω := by
    by_cases h : ω ∈ W
    · simpa [G, H, h] using hon ω h
    · simpa [G, H, h, smul_eq_mul] using hoff ω h
  have hGbound : lpNorm G q P ≤ 15 * a := by
    have hmono : lpNorm G q P ≤ lpNorm ((3 * a) • fun ω => ‖A ω‖) (2 * q) P := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hW.compl]
      exact ENNReal.toReal_mono (hA.norm.const_smul _).eLpNorm_ne_top <|
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_le_eLpNorm_of_exponent_le hq2)
    refine hmono.trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity), lpNorm_norm hA.aestronglyMeasurable]
    calc
      _ ≤ (3 * a) * 5 := mul_le_mul_of_nonneg_left hAmom (by positivity)
      _ = _ := by ring
  have hHbound : lpNorm H q P ≤ 10 * (P.real W) ^ (1 / (2 * q.toReal)) := by
    have h := eLpNorm_indicator_le hW hq2 hAB
    rw [heq] at h
    have hfin : eLpNorm ((fun ω => ‖A ω‖) + fun ω => ‖B ω‖) (2 * q) P *
        P W ^ (1 / (2 * q.toReal)) ≠ ∞ :=
      ENNReal.mul_ne_top hAB.eLpNorm_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top P W)).ne
    have hh := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm, toReal_eLpNorm] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hab := lpNorm_add_le hA.norm (g := fun ω => ‖B ω‖) (hq.trans hq2)
    rw [lpNorm_norm hA.aestronglyMeasurable, lpNorm_norm hB.aestronglyMeasurable] at hab
    exact hab.trans (by linarith only [hAmom, hBmom])
  refine ⟨(hG.add hH).mono' hF (Filter.Eventually.of_forall hdom), ?_⟩
  exact (lpNorm_mono_real (hG.add hH) hdom).trans
    ((lpNorm_add_le hG hq).trans (add_le_add hGbound hHbound))

/-- The abstract Hölder bound of Section 15, on a unit-volume
spatial cell. The pointwise off-event input is from the update
(Section 11, Proposition p.update(a); the repair switch in Section 13).
The two moment bounds are the H6 consequence in Section 15 (H6 at Section 3,
proved at Section 14, Proposition p.moments). The contact probability
input is Section 14, or zero before the first admission. -/
theorem density_increment_lp {V : Type*} [MeasurableSpace V] {ν : Measure V}
    [IsProbabilityMeasure ν] {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    (W : Set Ω) (hW : MeasurableSet W) (u v : Ω → V → ℝ) (p : ℕ)
    (A B : Ω → ℝ) (hA : MemLp A (2 * q) P) (hB : MemLp B (2 * q) P)
    (hAmom : lpNorm A (2 * q) P ≤ 5) (hBmom : lpNorm B (2 * q) P ≤ 5)
    (hu : ∀ ω x, 0 ≤ u ω x ∧ u ω x ^ p ≤ A ω)
    (hv : ∀ ω x, 0 ≤ v ω x ∧ v ω x ^ p ≤ B ω)
    (hF : AEStronglyMeasurable (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) P)
    {a b : ℝ} (ha : 0 ≤ a) (hprob : P.real W ≤ b)
    (hoff : ∀ ω ∉ W, ∀ x, |v ω x ^ p - u ω x ^ p| ≤ 3 * a * u ω x ^ p) :
    MemLp (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) q P ∧
    lpNorm (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) q P ≤
      15 * a + 10 * b ^ (1 / (2 * q.toReal)) := by
  have hb (ω : Ω) (c : ℝ) (hc : ∀ x, |v ω x ^ p - u ω x ^ p| ≤ c) :
      ‖∫ x, |v ω x ^ p - u ω x ^ p| ∂ν‖ ≤ c := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (integrable_const c) (Filter.Eventually.of_forall hc) (μ := ν))
  have h := lpNorm_increment hq hqtop hW hF hA hB hAmom hBmom ha
    (fun ω hω => hb ω _ fun x => (hoff ω hω x).trans <|
      mul_le_mul_of_nonneg_left ((hu ω x).2.trans (le_abs_self _)) (by positivity))
    (fun ω _ => hb ω _ fun x => by
      have h := abs_sub_le (v ω x ^ p) 0 (u ω x ^ p)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg (hv ω x).1 _),
        abs_of_nonneg (pow_nonneg (hu ω x).1 _), add_comm] at h
      exact h.trans (add_le_add ((hu ω x).2.trans (le_abs_self _))
        ((hv ω x).2.trans (le_abs_self _))))
  have hbprob : (P.real W) ^ (1 / (2 * q.toReal)) ≤ b ^ (1 / (2 * q.toReal)) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hprob (by positivity)
  exact ⟨h.1, h.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    hbprob (by norm_num : (0 : ℝ) ≤ 10)) _)⟩

end IsotropicDrift.CoverProb
