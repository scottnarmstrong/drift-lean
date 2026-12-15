/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Independence.Basic
import IsotropicDrift.Foundations.Moments2.Independent
import Mathlib.Analysis.Real.Sqrt

/-!
# Moments of stationary block averages

The decomposition and the independent-class moment estimate in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem norm_eq_moment {q : ℕ} (hq : q ≠ 0) {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) :
    lpNorm F q P = (∫ ω, |F ω| ^ q ∂P) ^ (1 / (q : ℝ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq) (by simp) hF]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, one_div]

omit [IsProbabilityMeasure P] in
private theorem pow_lpNorm {q : ℕ} (hq : q ≠ 0) {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) : lpNorm F q P ^ q = ∫ ω, |F ω| ^ q ∂P := by
  rw [norm_eq_moment hq hF, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_one]

/-- The centred sum over the active colour classes of a block.
Here each subtype is one class and independence is used only within that subtype.
The constant from Section 15 depends on q, uniformly in the block and the law. -/
theorem exists_coloured_sum_bound (q : ℕ) (hq : Even q) (hq1 : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        [DecidableEq κ] (s : Finset ι) (colour : ι → κ) (Y : ι → Ω → ℝ) (a : ℝ),
        0 ≤ a → (∀ i, Measurable (Y i)) →
        (∀ i ∈ s, MemLp (Y i) q P) → (∀ i ∈ s, (∫ ω, Y i ω ∂P) = 0) →
        (∀ i ∈ s, lpNorm (Y i) q P ≤ a) →
        (∀ c ∈ s.image colour, iIndepFun
          (fun i : (s.filter (fun i => colour i = c)) => Y i) P) →
        lpNorm (fun ω => ∑ i ∈ s, Y i ω) q P ≤
          C * (Real.sqrt (s.image colour).card * Real.sqrt s.card) * a := by
  obtain ⟨C, hC, hmoment⟩ := Moments2.exists_even_moment_bound q hq
  refine ⟨C, hC, ?_⟩
  intro Ω ι κ _ P _ _ s colour Y a ha hY hmem hmean hbound hind
  classical
  have hq0 : q ≠ 0 := by omega
  have hq' : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq1
  let t := s.image colour
  let fiber := fun c => s.filter (fun i => colour i = c)
  let Z := fun c => ∑ i ∈ fiber c, Y i
  have hZ (c : κ) : MemLp (Z c) q P :=
    memLp_finsetSum' _ fun i hi => hmem i (mem_filter.1 hi).1
  have hZb c (hc : c ∈ t) : lpNorm (Z c) q P ≤ C * Real.sqrt (fiber c).card * a := by
    have heq (ω : Ω) : (∑ i ∈ (fiber c).attach, Y (i : ι) ω) = Z c ω := by
      rw [show Z c ω = ∑ i ∈ fiber c, Y i ω from Finset.sum_apply _ _ _]
      exact sum_attach (fiber c) (fun i => Y i ω)
    have hcard : (fiber c).attach.card = (fiber c).card := card_attach
    have h := hmoment (fiber c).attach (fun i : fiber c => Y (i : ι)) a ha (hind c hc)
      (fun i => hY i)
      (fun i _ => by simpa only [Real.norm_eq_abs] using
        (hmem i (mem_filter.1 i.property).1).integrable_norm_pow hq0)
      (fun i _ => hmean i (mem_filter.1 i.property).1)
      (fun i _ => by
        rw [← pow_lpNorm hq0 (hY i).aestronglyMeasurable]
        exact pow_le_pow_left₀ lpNorm_nonneg (hbound i (mem_filter.1 i.property).1) _)
    simp only [heq, hcard] at h
    apply le_of_pow_le_pow_left₀ hq0 (by positivity)
    rw [pow_lpNorm hq0 (hZ c).aestronglyMeasurable]
    exact h
  have hsum : ∑ c ∈ t, Z c = ∑ i ∈ s, Y i := by
    exact sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem _ hi) _
  have hcard : ∑ c ∈ t, (fiber c).card = s.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_eq_self.2 fun i hi => mem_image_of_mem _ hi
  have hsqrt : ∑ c ∈ t, Real.sqrt (fiber c).card ≤
      Real.sqrt t.card * Real.sqrt s.card := by
    have h := Real.sum_sqrt_mul_sqrt_le (f := fun _ => 1)
      (g := fun c => ((fiber c).card : ℝ)) t (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)
    have hcard' : ∑ c ∈ t, ((fiber c).card : ℝ) = s.card := by exact_mod_cast hcard
    simpa [hcard'] using h
  have happly : (fun ω => ∑ i ∈ s, Y i ω) = ∑ c ∈ t, Z c := by
    rw [hsum]
    exact funext fun ω => (Finset.sum_apply ω s Y).symm
  rw [happly]
  calc
    _ ≤ ∑ c ∈ t, lpNorm (Z c) q P := lpNorm_sum_le (fun c _ => hZ c) hq'
    _ ≤ ∑ c ∈ t, C * Real.sqrt (fiber c).card * a := sum_le_sum hZb
    _ = C * (∑ c ∈ t, Real.sqrt (fiber c).card) * a := by
      rw [mul_sum, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC.le) ha

/-- The stationarity and telescoping identities of Section 15.
The X's are the integrals over the unit cells of the block.
The same mean for each cell is the stationarity input from H1 (Section 3)
and the translation invariance assumption (A1, Section 1). -/
theorem stationary_block_decomposition {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ℕ → ι → Ω → ℝ) (m : ℕ → ℝ) (n : ℕ)
    (hX : ∀ k i, Integrable (X k i) P)
    (hm : ∀ k i, (∫ ω, X k i ω ∂P) = m k) (hzero : ∀ i ω, X 0 i ω = 1) :
    (∫ ω, (∑ i ∈ s, X n i ω) / s.card ∂P) = m n ∧
    ∀ ω, (∑ i ∈ s, X n i ω) / s.card - m n =
      ∑ k ∈ range n, (∑ i ∈ s, (X (k + 1) i ω - X k i ω -
        (∫ ω', X (k + 1) i ω' - X k i ω' ∂P))) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  constructor
  · rw [integral_div, integral_finsetSum _ (fun i _ => hX n i)]
    simp only [hm, sum_const, nsmul_eq_mul]
    field_simp
  · intro ω
    have h0 : m 0 = 1 := by
      obtain ⟨i, _⟩ := hs
      rw [← hm 0 i]
      simp only [hzero, integral_const, probReal_univ, one_smul]
    have hdiff (k : ℕ) (i : ι) : (∫ ω', X (k + 1) i ω' - X k i ω' ∂P) = m (k + 1) - m k := by
      rw [integral_sub (hX _ _) (hX _ _), hm, hm]
    simp_rw [hdiff, sub_sub_sub_comm (X _ _ _) (X _ _ _) (m _) (m _),
      sum_sub_distrib, sub_div]
    let B := fun k => (∑ i ∈ s, X k i ω) / (s.card : ℝ) - (∑ _i ∈ s, m k) / (s.card : ℝ)
    change _ = ∑ k ∈ range n, (B (k + 1) - B k)
    rw [sum_range_sub]
    simp only [B, hzero, h0, sub_self, sub_zero, sum_const, nsmul_eq_mul]
    field_simp

end IsotropicDrift.CoverProb
