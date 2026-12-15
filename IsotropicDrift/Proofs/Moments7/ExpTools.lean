/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import Mathlib.Analysis.Complex.Exponential
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Proofs.Moments1.HolderSlack
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exponential moments of lists (Section 14)

A *block* is a random variable `T` with a weight `w > 0` and a cost `c` such that
`E exp(T/w) ≤ exp(c/w)`. Blocks add under Hölder's inequality (weights and costs add), and a block
of weight at most one gives `E exp T ≤ exp c`. The blocks of Step 8 are lists of functions of
`ω_m` on sets at mutual distance greater than `3^m`: the expectation of the exponential factorises
by (A3). A mark contributes `E e^{κ J} ≤ exp(e^κ P[J = 1])`, and a drift summand
`0 ≤ X ≤ O_{Γ₁}(σ)` contributes `E e^{X/(2σ)} ≤ e^{3/2}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset PDE
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `E e^{X/(2σ)} ≤ e^{3/2}` for `X ≤ O_{Γ₁}(σ)` (Section 14). -/
theorem mom7_lintegral_exp_gamma [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {σ : ℝ} (hσ : 0 < σ) (h : IsBigOGammaOne P (fun ω => ENNReal.ofReal (Y ω)) σ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω / (2 * σ))) ∂P ≤
      ENNReal.ofReal (Real.exp (3 / 2)) := by
  set E : ℕ → Set Ω := fun n =>
    {ω | ENNReal.ofReal (((n : ℝ) + 1) * σ) < ENNReal.ofReal (Y ω)} with hE
  set v : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (((n : ℝ) + 2) / 2)) with hv
  have hEm (n : ℕ) : NullMeasurableSet (E n) P :=
    nullMeasurableSet_lt aemeasurable_const hY.ennreal_ofReal
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (Y ω / (2 * σ))) ≤
      ENNReal.ofReal (Real.exp (1 / 2)) + ∑' n, (E n).indicator (fun _ => v n) ω := by
    rcases le_or_gt (Y ω) σ with h1 | h1
    · refine le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h1]
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum (⌈Y ω / σ⌉₊ - 2)))
      have h2 : 1 < Y ω / σ := (one_lt_div hσ).2 h1
      have h3 : 2 ≤ ⌈Y ω / σ⌉₊ := by
        have : 1 < ⌈Y ω / σ⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h2)
        omega
      set n := ⌈Y ω / σ⌉₊ - 2 with hn
      have hcast : (n : ℝ) + 2 = ⌈Y ω / σ⌉₊ := by
        have : n + 2 = ⌈Y ω / σ⌉₊ := by omega
        exact_mod_cast this
      have h4 : (n : ℝ) + 1 < Y ω / σ := by
        have h5 : n + 1 < ⌈Y ω / σ⌉₊ := by omega
        have := Nat.lt_ceil.1 h5
        exact_mod_cast this
      have h6 : Y ω / σ ≤ (n : ℝ) + 2 := hcast ▸ Nat.le_ceil _
      have h7 : ((n : ℝ) + 1) * σ < Y ω := (lt_div_iff₀ hσ).1 h4
      have hmem : ω ∈ E n := (ENNReal.ofReal_lt_ofReal_iff (hσ.trans h1)).2 h7
      rw [Set.indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h8 : Y ω / (2 * σ) = (Y ω / σ) / 2 := by ring
      rw [h8]
      linarith only [h6]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (aemeasurable_const.indicator₀ (hEm n))]
  set q : ℝ := Real.exp (-(1 / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hterm (n : ℕ) : ∫⁻ ω, (E n).indicator (fun _ => v n) ω ∂P ≤ ENNReal.ofReal (q ^ n) := by
    rw [lintegral_indicator_const₀ (hEm n)]
    have h1 : P (E n) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) :=
      h ((n : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left h1 bot_le).trans_eq ?_
    rw [hv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hq, ← Real.exp_nat_mul]
    congr 2
    ring
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq0 n)
    (summable_geometric_of_lt_one hq0 hq1), tsum_geometric_of_lt_one hq0 hq1,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (inv_nonneg.2 (by linarith only [hq1]))]
  refine ENNReal.ofReal_le_ofReal ?_
  set t : ℝ := Real.exp (1 / 2) with ht
  have ht1 : 13 / 8 ≤ t := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linarith only [this]
  have ht0 : 0 < t := Real.exp_pos _
  have ht2 : 0 < t - 1 := by linarith only [ht1]
  have hqt : q = t⁻¹ := by rw [hq, ht, Real.exp_neg]
  have h3 : Real.exp (3 / 2) = t ^ 3 := by
    rw [ht, ← Real.exp_nat_mul]
    norm_num
  have h4 : (1 - q)⁻¹ = t / (t - 1) := by
    rw [hqt, show 1 - t⁻¹ = (t - 1) / t by rw [sub_div, div_self ht0.ne', one_div], inv_div]
  rw [h3, h4]
  have h5 : 1 ≤ t * (t - 1) := by
    have := mul_le_mul ht1 (show (5 : ℝ) / 8 ≤ t - 1 by linarith only [ht1])
      (by norm_num) ht0.le
    linarith only [this]
  have h6 : t / (t - 1) ≤ t * t := by
    rw [div_le_iff₀ ht2]
    have := mul_le_mul_of_nonneg_left h5 ht0.le
    linarith only [this]
  have h7 : t + t * t ≤ t ^ 3 := by
    have h8 : 1 + t ≤ t * t := by linarith only [h5, ht1]
    have := mul_le_mul_of_nonneg_left h8 ht0.le
    linarith only [this, show t * (t * t) = t ^ 3 by ring,
      show t * (1 + t) = t + t * t by ring]
  linarith only [h6, h7]

/-- A mark: `E e^{κ J} ≤ exp(e^κ p)` if `J` is the indicator of an event of probability at
most `p`. -/
theorem mom7_lintegral_exp_mark [IsProbabilityMeasure P] {B : Set Ω}
    (hB : NullMeasurableSet B P) (κ : ℝ) {p : ℝ} (hp : 0 ≤ p) (h : P B ≤ ENNReal.ofReal p) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (B.indicator (fun _ => κ) ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (Real.exp κ * p)) := by
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (B.indicator (fun _ => κ) ω)) ≤
      1 + B.indicator (fun _ => ENNReal.ofReal (Real.exp κ)) ω := by
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
      exact le_add_left le_rfl
    · simp only [Set.indicator_of_notMem hω, Real.exp_zero, ENNReal.ofReal_one, add_zero,
        le_refl]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const₀ hB]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h bot_le)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.exp_pos _).le hp)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- **Independence of a list** (A3): for functions of `ω_m` on open sets at mutual distance at
least `ρ > 3^m`, the expectation of the exponential of the sum factorises. -/
theorem mom7_lintegral_exp_sum_indep {d : ℕ} [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ)
    {ρ : ℝ} (hρ : (3 : ℝ) ^ m < ρ) (s : Finset ι) (U : ι → Set (Vec d))
    (hopen : ∀ i ∈ s, IsOpen (U i))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, ρ ≤ dist x y)
    (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, ∃ g : Ω → ℝ, Measurable[fieldSigma a bs m (U i)] g ∧ X i =ᵐ[P] g) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, X i ω)) ∂P =
      ∏ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (X i ω)) ∂P := by
  choose g hg hgX using fun i : s => hX i.1 i.2
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  have hind : iIndepFun (fun (i : s) ω => ENNReal.ofReal (Real.exp (g i ω))) P :=
    Foundations.iIndepFun_fieldSigma hscale m hρ (fun i : s => U i.1)
      (fun i => hopen i.1 i.2)
      (fun i j hij => hsep i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h))
      (fun i => hf.comp (hg i))
  have hmeas (i : s) : Measurable fun ω => ENNReal.ofReal (Real.exp (g i ω)) :=
    hf.comp ((hg i).mono (Foundations.fieldSigma_le henv _ _) le_rfl)
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (univ : Finset s) _ hind hmeas
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, X i ω)) ∂P =
      ∫⁻ ω, ∏ i : s, ENNReal.ofReal (Real.exp (g i ω)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hgX] with ω hω
    rw [← sum_coe_sort s, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    exact prod_congr rfl fun i _ => by rw [hω i]
  rw [h1, h, ← prod_coe_sort s]
  refine prod_congr rfl fun i _ => lintegral_congr_ae ?_
  filter_upwards [hgX i] with ω hω
  rw [hω]

/-- **Hölder over lists**: blocks add. If `E exp(T_i/w_i) ≤ exp(c_i/w_i)` for every `i`, then
`E exp(∑T/∑w) ≤ exp(∑c/∑w)`. -/
theorem mom7_block_sum [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty)
    (T : ι → Ω → ℝ) (w c : ι → ℝ) (hT : ∀ i ∈ s, AEMeasurable (T i) P)
    (hw : ∀ i ∈ s, 0 < w i)
    (h : ∀ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (T i ω / w i)) ∂P ≤
      ENNReal.ofReal (Real.exp (c i / w i))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i ∈ s, T i ω) / ∑ i ∈ s, w i)) ∂P ≤
      ENNReal.ofReal (Real.exp ((∑ i ∈ s, c i) / ∑ i ∈ s, w i)) := by
  set W := ∑ i ∈ s, w i with hW
  have hW0 : 0 < W := sum_pos hw hs
  have hsum : ∑ i ∈ s, w i / W ≤ 1 := by
    rw [← sum_div, ← hW, div_self hW0.ne']
  have key := Moments1.lintegral_prod_pow_le_of_sum_le_one (μ := P) s
    (f := fun i ω => ENNReal.ofReal (Real.exp (T i ω / w i)))
    (fun i hi => (Real.measurable_exp.comp_aemeasurable
      ((hT i hi).div_const _)).ennreal_ofReal)
    (p := fun i => w i / W) (fun i hi => (div_pos (hw i hi) hW0).le) hsum
  have hpow (x : ι → ℝ) : ∏ i ∈ s, ENNReal.ofReal (Real.exp (x i / w i)) ^ (w i / W) =
      ENNReal.ofReal (Real.exp ((∑ i ∈ s, x i) / W)) := by
    rw [sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine prod_congr rfl fun i hi => ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    have := (hw i hi).ne'
    have := hW0.ne'
    congr 2
    field_simp
  refine le_trans (le_of_eq ?_) (key.trans (le_trans ?_ (hpow c).le))
  · exact lintegral_congr fun ω => (hpow fun i => T i ω).symm
  · exact prod_le_prod fun i hi => ENNReal.rpow_le_rpow (h i hi) (div_pos (hw i hi) hW0).le

/-- A block of weight at most one gives `E exp S ≤ exp c`. -/
theorem mom7_block_final [IsProbabilityMeasure P] {S : Ω → ℝ} {W c : ℝ}
    (hS : AEMeasurable S P) (hW0 : 0 < W) (hW1 : W ≤ 1)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω / W)) ∂P ≤
      ENNReal.ofReal (Real.exp (c / W))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω)) ∂P ≤ ENNReal.ofReal (Real.exp c) := by
  have key := Moments1.lintegral_prod_pow_le_of_sum_le_one (μ := P) (univ : Finset Unit)
    (f := fun _ ω => ENNReal.ofReal (Real.exp (S ω / W)))
    (fun _ _ => (Real.measurable_exp.comp_aemeasurable (hS.div_const _)).ennreal_ofReal)
    (p := fun _ => W) (fun _ _ => hW0.le) (by simpa using hW1)
  have hpow (x : ℝ) : ENNReal.ofReal (Real.exp (x / W)) ^ W = ENNReal.ofReal (Real.exp x) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      div_mul_cancel₀ _ hW0.ne']
  simp only [univ_unique, prod_singleton, hpow] at key
  exact key.trans ((ENNReal.rpow_le_rpow h hW0.le).trans_eq (hpow c))

end IsotropicDrift.Moments7

end
