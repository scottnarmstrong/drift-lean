/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Exponential

/-! # Hölder assembly in the last-core-hit estimate -/

public section

open MeasureTheory Finset

namespace IsotropicDrift.SeparatedProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_weighted_prod {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1)
    (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (hi : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∏ i ∈ s, f i ω ^ w i) P ∧
    (∫ ω, ∏ i ∈ s, f i ω ^ w i ∂P) ≤ ∏ i ∈ s, (∫ ω, f i ω ∂P) ^ w i := by
  let F (i : ι) (ω : Ω) := ENNReal.ofReal (f i ω)
  have hm (i) (his : i ∈ s) : AEMeasurable (F i) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi i his).aemeasurable
  have he (i) (his : i ∈ s) :
      (∫⁻ ω, F i ω ∂P) = ENNReal.ofReal (∫ ω, f i ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i his) (Filter.Eventually.of_forall (hf i his))).symm
  have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) s (g := fun _ => (1 : ENNReal))
    aemeasurable_const hm (1 - ∑ i ∈ s, w i) (p := w) (by ring) (sub_nonneg.mpr hs) hw
  simp only [ENNReal.one_rpow, one_mul, lintegral_const, measure_univ, mul_one] at h
  rw [Finset.prod_congr rfl fun i his => by rw [he i his]] at h
  have heq (ω : Ω) :
      (∏ i ∈ s, F i ω ^ w i) = ENNReal.ofReal (∏ i ∈ s, f i ω ^ w i) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i his => Real.rpow_nonneg (hf i his ω) _)]
    exact Finset.prod_congr rfl fun i his =>
      ENNReal.ofReal_rpow_of_nonneg (hf i his ω) (hw i his)
  simp only [heq] at h
  have hfin : ∏ i ∈ s, ENNReal.ofReal (∫ ω, f i ω ∂P) ^ w i ≠ ⊤ :=
    ENNReal.prod_ne_top fun i his => ENNReal.rpow_ne_top_of_nonneg (hw i his) ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun ω => ∏ i ∈ s, f i ω ^ w i) P :=
    (Finset.aemeasurable_fun_prod s fun i his =>
      (hi i his).aemeasurable.pow_const _).aestronglyMeasurable
  have hn : 0 ≤ᵐ[P] fun ω => ∏ i ∈ s, f i ω ^ w i :=
    Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i his =>
      Real.rpow_nonneg (hf i his ω) _
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hn).2
    (h.trans_lt (lt_top_iff_ne_top.mpr hfin))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hmeas]
  refine (ENNReal.toReal_mono hfin h).trans_eq ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i his => by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg (hf i his))]

private noncomputable def dateWeight (j : ℕ) : ℝ := (100 * ((j : ℝ) + 1) ^ 2)⁻¹

private theorem dateWeight_pos (j : ℕ) : 0 < dateWeight j := by
  unfold dateWeight
  positivity

private theorem sum_dateWeight_le {s : Finset ℕ} {t : ℕ} (hs : s ⊆ Icc 9 t) :
    ∑ j ∈ s, dateWeight j ≤ 1 / 500 := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hsub : s.map e ⊆ Ioc 9 (t + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    have hj' := mem_Icc.mp (hs hj)
    exact mem_Ioc.mpr ⟨by change 9 < j + 1; omega, by change j + 1 ≤ t + 1; omega⟩
  by_cases ht : 9 ≤ t + 1
  · have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 9) (n := t + 1) (by decide) ht
    have he : ∑ j ∈ s, dateWeight j =
        (1 / 100 : ℝ) * ∑ j ∈ s.map e, ((j : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum, sum_map]
      apply sum_congr rfl
      intro j _
      simp only [e, Function.Embedding.coeFn_mk, Nat.cast_succ, dateWeight, mul_inv]
      norm_num
    rw [he]
    have hsum := (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => inv_nonneg.mpr (sq_nonneg (i : ℝ)))).trans h
    have hfinal := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have hinv : 0 ≤ ((↑(t + 1) : ℝ))⁻¹ := by positivity
    have hb : ((9 : ℝ)⁻¹ - (↑(t + 1) : ℝ)⁻¹) ≤ (9 : ℝ)⁻¹ :=
      sub_le_self _ hinv
    exact hfinal.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by norm_num))
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have hh := mem_Icc.mp (hs hj)
      omega
    simp [he]

private theorem date_product_bound (s : Finset ℕ) (L : ℕ → ℝ)
    (hL : ∀ j ∈ s, 0 ≤ L j) (b : ℕ → ℝ) (hb : ∀ j ∈ s, 0 ≤ b j)
    (h : ∀ j ∈ s, L j ≤ 1 + b j) (hsmall : Real.exp (∑ i ∈ s, b i) ≤ 1.001) :
    ∏ j ∈ s, L j ^ dateWeight j ≤ 1.001 := by
  have hw (j : ℕ) : dateWeight j ≤ 1 := by
    rw [dateWeight, inv_le_one₀ (show 0 < 100 * ((j : ℝ) + 1) ^ 2 by positivity)]
    have hh : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hh' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hh 2
    linarith only [hh']
  refine le_trans ?_ hsmall
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun j hj => Real.rpow_nonneg (hL j hj) _)
  intro j hj
  have he : 1 + b j ≤ Real.exp (b j) := by rw [add_comm]; exact Real.add_one_le_exp (b j)
  calc
    _ ≤ Real.exp (b j) ^ dateWeight j :=
      Real.rpow_le_rpow (hL j hj) ((h j hj).trans he) (dateWeight_pos j).le
    _ ≤ Real.exp (b j) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (hb j hj)) (hw j)
    _ = _ := Real.rpow_one _

private theorem holder_dates (s : Finset ℕ) {t : ℕ} (hs : s ⊆ Icc 9 t)
    (F : ℕ → Ω → ℝ) (hF : ∀ j ∈ s, ∀ ω, 0 ≤ F j ω)
    (hFi : ∀ j ∈ s, Integrable (F j) P)
    (A B : Ω → ℝ) (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω)
    (hAi : Integrable A P) (hBi : Integrable B P) :
    Integrable (fun ω => A ω ^ (1 / 2 : ℝ) * (B ω ^ (7 / 16 : ℝ) *
      ∏ j ∈ s, F j ω ^ dateWeight j)) P ∧
    (∫ ω, A ω ^ (1 / 2 : ℝ) * (B ω ^ (7 / 16 : ℝ) *
      ∏ j ∈ s, F j ω ^ dateWeight j) ∂P) ≤
      (∫ ω, A ω ∂P) ^ (1 / 2 : ℝ) * ((∫ ω, B ω ∂P) ^ (7 / 16 : ℝ) *
        ∏ j ∈ s, (∫ ω, F j ω ∂P) ^ dateWeight j) := by
  let f : Option (Option ℕ) → Ω → ℝ := fun i => i.elim A (fun j => j.elim B F)
  let w : Option (Option ℕ) → ℝ := fun i => i.elim (1 / 2) (fun j => j.elim (7 / 16) dateWeight)
  have hw : ∀ i ∈ insertNone (insertNone s), 0 ≤ w i := by
    rintro (_ | (_ | j)) _
    · norm_num [w]
    · norm_num [w]
    · exact (dateWeight_pos j).le
  have hsum : ∑ i ∈ insertNone (insertNone s), w i ≤ 1 := by
    simp only [sum_insertNone, w, Option.elim]
    linarith only [sum_dateWeight_le hs]
  have hf : ∀ i ∈ insertNone (insertNone s), ∀ ω, 0 ≤ f i ω := by
    rintro (_ | (_ | j)) hj
    · exact hA
    · exact hB
    · exact hF j (by simpa using hj)
  have hi : ∀ i ∈ insertNone (insertNone s), Integrable (f i) P := by
    rintro (_ | (_ | j)) hj
    · exact hAi
    · exact hBi
    · exact hFi j (by simpa using hj)
  simpa only [prod_insertNone, f, w, Option.elim] using
    integral_weighted_prod (insertNone (insertNone s)) f w hw hsum hf hi

private theorem hit_factor (U D r L Y T : ℝ)
    (hr : 0 < r) (hr1 : 1 ≤ r) (hD : 0 ≤ D)
    (hscale : (2 : ℝ) ^ (U + 1) ≤ r ^ (D / 100))
    (hL : 0 ≤ L) (hL' : L ≤ 1.001) (_hY : 0 ≤ Y) (hY' : Y ^ (1 / 2 : ℝ) ≤ r ^ (D / 8))
    (hT : 0 ≤ T) (hT' : T ≤ 2 * r ^ (-D / 2)) :
    (2 : ℝ) ^ U * (Y ^ (1 / 2 : ℝ) * (T ^ (7 / 16 : ℝ) * L)) ≤ r ^ (-D / 12) := by
  have hcoef : (2 : ℝ) ^ (7 / 16 : ℝ) * 1.001 ≤ 2 := by
    have hle : (2 : ℝ) ^ (7 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      norm_num
    linarith only [hle, hs]
  have ht : T ^ (7 / 16 : ℝ) ≤ (2 : ℝ) ^ (7 / 16 : ℝ) * r ^ (-7 * D / 32) := by
    refine (Real.rpow_le_rpow hT hT' (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 2
    ring
  calc
    _ ≤ (2 : ℝ) ^ U * (r ^ (D / 8) * (((2 : ℝ) ^ (7 / 16 : ℝ) *
          r ^ (-7 * D / 32)) * 1.001)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hY' (mul_le_mul ht hL' hL (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ U * ((2 : ℝ) ^ (7 / 16 : ℝ) * 1.001)) * r ^ (-3 * D / 32) := by
      rw [show (-3 * D / 32 : ℝ) = D / 8 + -7 * D / 32 by ring, Real.rpow_add hr]
      ring
    _ ≤ (2 : ℝ) ^ (U + 1) * r ^ (-3 * D / 32) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity))
        (by positivity)
    _ ≤ r ^ (D / 100) * r ^ (-3 * D / 32) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hD])

/-- Hölder assembly of Section 14. The assumptions are the contact
moment, the moments of the date factors, the two displayed inequalities, and the
base-scale smallness bounds used in this step. -/
theorem moment_step_one (t : ℕ) (U D H : ℝ) (r : ℕ → ℝ)
    (Z Y M : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (E W : ℕ → Set Ω)
    (_hU : 0 ≤ U) (hD : 0 ≤ D) (hH : 0 ≤ H) (hr : ∀ s, 0 < r s)
    (hr1 : ∀ s, 1 ≤ r s)
    (hscale : ∀ b ∈ Icc 9 t, (2 : ℝ) ^ (U + 1) ≤ r (b - 9) ^ (D / 100))
    (hE : ∀ b ∈ Icc 9 t, E b ⊆ W b)
    (hZ : ∀ j ω, 0 ≤ Z j ω) (hY : ∀ b ω, 0 ≤ Y b ω) (hM : ∀ b ω, 0 ≤ M b ω)
    (hZi : ∀ j ∈ Icc 9 t, Integrable (fun ω =>
      Z j ω ^ (U / (100 * ((j : ℝ) + 1) ^ 2)⁻¹)) P)
    (hZm : ∀ j ∈ Icc 9 t, (∫ ω, Z j ω ^ (U / (100 * ((j : ℝ) + 1) ^ 2)⁻¹) ∂P) ≤
      1 + 2 * r (j - 9) ^ (-D / 2))
    (hWi : ∀ b ∈ Icc 9 t, Integrable
      ((W b).indicator (fun ω => H ^ ((16 / 7) * U * N b ω))) P)
    (hWm : ∀ b ∈ Icc 9 t, (∫ ω, (W b).indicator
      (fun ω => H ^ ((16 / 7) * U * N b ω)) ω ∂P) ≤ 2 * r (b - 9) ^ (-D / 2))
    (hYi : ∀ b ∈ Icc 9 t, Integrable (fun ω => Y b ω ^ 2) P)
    (hchain : ∀ b ∈ Icc 9 t,
      (∀ ω, (E b).indicator (fun ω => M b ω ^ U) ω ≤ (2 : ℝ) ^ U * H ^ (U * N b ω) * Y b ω) ∧
      (∫ ω, Y b ω ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ r (b - 9) ^ (D / 8))
    (hlast : (∫ ω, 2 * M t ω ^ U ∂P) ≤ 2 * (2 : ℝ) ^ U *
      ((∫ ω, ∏ j ∈ Icc 9 t, Z j ω ^ U ∂P) +
        ∑ b ∈ Icc 9 t, ∫ ω, (E b).indicator (fun ω => M b ω ^ U) ω *
          ∏ j ∈ Ioc b t, Z j ω ^ U ∂P))
    (hsmall : Real.exp (∑ j ∈ Icc 9 t, 2 * r (j - 9) ^ (-D / 2)) ≤ 1.001)
    (htail : ∑ b ∈ Icc 9 t, r (b - 9) ^ (-D / 12) ≤ 1 / 2) :
    (∫ ω, 2 * M t ω ^ U ∂P) ≤ 4 * (2 : ℝ) ^ U := by
  let F (j : ℕ) (ω : Ω) := Z j ω ^ (U / dateWeight j)
  have hFp (j ω) : F j ω ^ dateWeight j = Z j ω ^ U := by
    rw [← Real.rpow_mul (hZ j ω), div_mul_cancel₀ _ (dateWeight_pos j).ne']
  have hFn (j ω) : 0 ≤ F j ω := Real.rpow_nonneg (hZ j ω) _
  have hprod (s : Finset ℕ) (hs : s ⊆ Icc 9 t) :
      ∏ j ∈ s, (∫ ω, F j ω ∂P) ^ dateWeight j ≤ 1.001 := by
    refine date_product_bound s _ (fun j _ => integral_nonneg (hFn j))
      (fun j => 2 * r (j - 9) ^ (-D / 2)) (fun j _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (hr _).le _))
      (fun j hj => hZm j (hs hj)) ?_
    exact (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (hr (j - 9)).le _)))).trans hsmall
  have hno : (∫ ω, ∏ j ∈ Icc 9 t, Z j ω ^ U ∂P) ≤ 1.001 := by
    have h := integral_weighted_prod (Icc 9 t) F dateWeight (fun j _ => (dateWeight_pos j).le)
      ((sum_dateWeight_le (t := t) le_rfl).trans (by norm_num))
      (fun j _ => hFn j) hZi
    have hb := h.2
    simp only [hFp] at hb
    exact hb.trans (hprod _ le_rfl)
  have hhit (b) (hb : b ∈ Icc 9 t) :
      (∫ ω, (E b).indicator (fun ω => M b ω ^ U) ω *
        ∏ j ∈ Ioc b t, Z j ω ^ U ∂P) ≤ r (b - 9) ^ (-D / 12) := by
    let A (ω : Ω) := Y b ω ^ (2 : ℕ)
    let B := (W b).indicator (fun ω => H ^ ((16 / 7) * U * N b ω))
    have hBn (ω) : 0 ≤ B ω := Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg hH _) _
    have hAp (ω) : A ω ^ (1 / 2 : ℝ) = Y b ω := by
      dsimp [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hY b ω)]
      norm_num
    have hBp (ω) : B ω ^ (7 / 16 : ℝ) =
        (W b).indicator (fun x => H ^ (U * N b x)) ω := by
      by_cases hw : ω ∈ W b
      · simp only [B, Set.indicator_of_mem hw, ← Real.rpow_mul hH]
        congr 1
        ring
      · simp only [B, Set.indicator_of_notMem hw]
        exact Real.zero_rpow (by norm_num)
    have hs : Ioc b t ⊆ Icc 9 t := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp hb).1.trans (mem_Ioc.mp hj).1.le, (mem_Ioc.mp hj).2⟩
    have hholder := holder_dates (Ioc b t) hs F (fun j _ => hFn j) (fun j hj => hZi j (hs hj))
      A B (fun _ => sq_nonneg _) hBn (hYi b hb) (hWi b hb)
    have hpoint (ω) : (E b).indicator (fun x => M b x ^ U) ω *
          (∏ j ∈ Ioc b t, Z j ω ^ U) ≤
        (2 : ℝ) ^ U * (A ω ^ (1 / 2 : ℝ) * (B ω ^ (7 / 16 : ℝ) *
          ∏ j ∈ Ioc b t, F j ω ^ dateWeight j)) := by
      simp only [hAp, hBp, hFp]
      have hp : 0 ≤ ∏ j ∈ Ioc b t, Z j ω ^ U :=
        prod_nonneg fun j _ => Real.rpow_nonneg (hZ j ω) _
      by_cases he : ω ∈ E b
      · rw [Set.indicator_of_mem (hE b hb he)]
        convert mul_le_mul_of_nonneg_right ((hchain b hb).1 ω) hp using 1
        ring
      · rw [Set.indicator_of_notMem he, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (hY b ω)
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg hH _) _) hp))
    have hleft : 0 ≤ᵐ[P] (fun ω => (E b).indicator (fun x => M b x ^ U) ω *
          ∏ j ∈ Ioc b t, Z j ω ^ U) :=
      Filter.Eventually.of_forall fun ω => mul_nonneg
        (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (hM b _) _) _)
        (prod_nonneg fun j _ => Real.rpow_nonneg (hZ j ω) _)
    have hfin : Integrable (fun ω => (2 : ℝ) ^ U * (A ω ^ (1 / 2 : ℝ) *
      (B ω ^ (7 / 16 : ℝ) * ∏ j ∈ Ioc b t, F j ω ^ dateWeight j))) P := by
      exact hholder.1.const_mul _
    refine (integral_mono_of_nonneg hleft hfin (Filter.Eventually.of_forall hpoint)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hholder.2 (by positivity)).trans ?_
    have hL : 0 ≤ ∏ j ∈ Ioc b t, (∫ ω, F j ω ∂P) ^ dateWeight j :=
      prod_nonneg fun j _ => Real.rpow_nonneg (integral_nonneg (hFn j)) _
    exact hit_factor U D _ _ _ _ (hr _) (hr1 _) hD (hscale b hb) hL (hprod _ hs)
      (integral_nonneg fun _ => sq_nonneg _) (hchain b hb).2 (integral_nonneg hBn) (hWm b hb)
  have hsum := (sum_le_sum fun b hb => hhit b hb).trans htail
  refine hlast.trans ?_
  calc
    _ ≤ 2 * (2 : ℝ) ^ U * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hno, hsum]) (by positivity)
    _ = _ := by ring

end IsotropicDrift.SeparatedProb
end
