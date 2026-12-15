/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.SeparatedProb.ScaleBounds
import IsotropicDrift.Proofs.ContractionStep.Stopping
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Data.Int.Interval

/-! # The cap-event tail (Section 14) -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The finite lattice window for the coincidence cap and the contact count. -/
theorem exists_lattice_window (z : Fin d → ℤ) (R : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ A : Finset (Fin d → ℤ), ∀ w : Fin d → ℤ,
      w ∈ A ↔ latticePoint w ∈ cube (latticePoint z) (c * (R : ℝ)) := by
  classical
  let M : ℕ := ⌈c * (R : ℝ)⌉₊
  let B := Fintype.piFinset fun i : Fin d => Finset.Icc (z i - M) (z i + M)
  let A := B.filter fun w => latticePoint w ∈ cube (latticePoint z) (c * (R : ℝ))
  refine ⟨A, fun w => ⟨fun h => (Finset.mem_filter.mp h).2, fun hw => ?_⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, hw⟩
  have hi := hw i (mem_univ i)
  change (z i : ℝ) - c * R / 2 < w i ∧ (w i : ℝ) < (z i : ℝ) + c * R / 2 at hi
  have hM : c * (R : ℝ) ≤ M := Nat.le_ceil _
  have hn := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) R)
  have hlo : (z i : ℝ) - (M : ℝ) ≤ w i := by linarith only [hi.1, hM, hn]
  have hhi : (w i : ℝ) ≤ (z i : ℝ) + (M : ℝ) := by linarith only [hi.2, hM, hn]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- A separated count has a measurable version when each site event has one. -/
theorem aemeasurable_sepFailureCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} (A : Finset (Fin d → ℤ)) (k : ℕ)
    (hF : ∀ w : Fin d → ℤ,
      NullMeasurableSet {ω | failure p run h (good p kit run h) w (X ω)} P) :
    AEMeasurable (fun ω => sepFailureCount p kit run h k A (X ω)) P := by
  classical
  choose F hMeas hEq using hF
  let S (ω : Ω) : Set (Finset (Fin d → ℤ)) :=
    {W | W ∈ A.powersetCard k ∧
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint w')) ∧
        ∀ w ∈ W, ω ∈ F w}
  have hS : Measurable S := by
    apply measurable_set_iff.mpr
    intro W
    apply measurable_to_prop
    have hpre : (fun ω => W ∈ S ω) ⁻¹' ({True} : Set Prop) = {ω | W ∈ S ω} := by
      ext ω
      change (W ∈ S ω) = True ↔ W ∈ S ω
      exact ⟨fun h => h ▸ trivial, fun h => propext ⟨fun _ => trivial, fun _ => h⟩⟩
    rw [hpre]
    by_cases hw : W ∈ A.powersetCard k ∧
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint w'))
    · have he : {ω | W ∈ S ω} = ⋂ w ∈ W, F w := by
        ext ω
        simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, hw.1, true_and]
        exact ⟨And.right, fun h => ⟨hw.2, h⟩⟩
      rw [he]
      exact W.measurableSet_biInter fun w _ => hMeas w
    · have he : {ω | W ∈ S ω} = ∅ := by
        ext ω
        exact ⟨fun h => (hw ⟨h.1, h.2.1⟩).elim, fun h => h.elim⟩
      rw [he]
      exact MeasurableSet.empty
  refine ⟨fun ω => (S ω).ncard, measurable_ncard.comp hS, ?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω hω
  rw [sepFailureCount, ← Set.ncard_coe_finset]
  congr 1
  ext W
  simp only [Finset.mem_coe, Finset.mem_filter, S, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun w _ => Eq.to_iff (hω w)

private theorem next_cap_witness {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {t j : ℕ} {z : Fin d → ℤ}
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w : Fin d → ℤ, latticePoint w ∈ cube (latticePoint z) (59 * p.S.r t) → w ∈ A)
    {ω : Realization d}
    (h : ∃ W : Finset (Fin d → ℤ), W.card = p.S.capN (j + 8) ∧
      (∀ w ∈ W, latticePoint w ∈ cube (latticePoint z) (59 * p.S.r t)) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 65 * p.S.r j ≤ dist (latticePoint w) (latticePoint w')) ∧
      ∀ w ∈ W, failure p run j (good p kit run j) w ω) :
    1 ≤ sepFailureCount p kit run j (p.S.capN (j + 8)) A ω := by
  classical
  obtain ⟨W, hcard, hmem, hsep, hfail⟩ := h
  have hr : 0 ≤ p.S.r j := by unfold ScaleParameters.r; positivity
  apply Finset.card_pos.mpr
  exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨fun w hw => hA w (hmem w hw), hcard⟩, fun w hw w' hw' hne =>
      (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 65) hr).trans
        (hsep w hw w' hw' hne), hfail⟩⟩

private theorem next_cap_at_date {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    (hd : 3 ≤ d) (hbase : 40 ≤ p.S.mBase) {t j : ℕ} (hjt : j < t) (htj : t - 9 ≤ j)
    (A : Finset (Fin d → ℤ)) (q : ℝ)
    (hF : ∀ w : Fin d → ℤ, NullMeasurableSet {ω | failure p run j (good p kit run j) w (X ω)} P ∧
      P {ω | failure p run j (good p kit run j) w (X ω)} ≤ ENNReal.ofReal q)
    (hM : ∫⁻ ω, (sepFailureCount p kit run j (p.S.capN (j + 8)) A (X ω) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (((A.card : ℝ) * q) ^ p.S.capN (j + 8) / (p.S.capN (j + 8)).factorial))
    (hI : (A.card : ℝ) * q ≤ p.S.r j ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) :
    P {ω | 1 ≤ sepFailureCount p kit run j (p.S.capN (j + 8)) A (X ω)} ≤
      ENNReal.ofReal (Real.exp (-(100 * (p.S.m t : ℝ) ^ 2))) := by
  classical
  let k := p.S.capN (j + 8)
  by_cases hq : 0 ≤ q
  · have hm := aemeasurable_sepFailureCount A k (fun w => (hF w).1)
    have hmark : P {ω | 1 ≤ sepFailureCount p kit run j k A (X ω)} ≤
        ∫⁻ ω, (sepFailureCount p kit run j k A (X ω) : ℝ≥0∞) ∂P :=
      meas_le_lintegral₀ ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable hm)
        (fun ω hw => by
          change 1 ≤ sepFailureCount p kit run j k A (X ω) at hw
          change (1 : ℝ≥0∞) ≤ (sepFailureCount p kit run j k A (X ω) : ℝ≥0∞)
          exact_mod_cast hw)
    have hna : 0 ≤ (A.card : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have hr : 0 ≤ p.S.r j := by unfold ScaleParameters.r; positivity
    have hpow :
        (p.S.r j ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) ^ k =
        p.S.r j ^ (-(7 * ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α) * k) / 8) := by
      rw [← Real.rpow_mul_natCast hr]
      congr 1
      ring
    have he := SeparatedProb.coincidence_exponents p.S hd hbase t j hjt htj
    refine hmark.trans (hM.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ ((A.card : ℝ) * q) ^ k :=
        div_le_self (pow_nonneg hna _) (Nat.one_le_cast.mpr (Nat.factorial_pos _))
      _ ≤ _ := pow_le_pow_left₀ hna hI _
      _ = _ := hpow
      _ ≤ _ := he.1.trans he.2.1
  · have hk : 1 ≤ k := capN_pos hd p.S (j + 8)
    have hsub : {ω | 1 ≤ sepFailureCount p kit run j k A (X ω)} ⊆
        ⋃ w ∈ A, {ω | failure p run j (good p kit run j) w (X ω)} := by
      intro ω hω
      have hpos : 0 < ((A.powersetCard k).filter (fun W =>
          (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 64 * p.S.r j ≤ dist (latticePoint w) (latticePoint w')) ∧
            ∀ w ∈ W, failure p run j (good p kit run j) w (X ω))).card := hω
      obtain ⟨W, hW⟩ := Finset.card_pos.mp hpos
      obtain ⟨hm, _, hf⟩ := Finset.mem_filter.mp hW
      obtain ⟨hWA, hWk⟩ := Finset.mem_powersetCard.mp hm
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (hWk ▸ hk)
      exact mem_iUnion₂.mpr ⟨w, hWA hw, hf w hw⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hz (w : Fin d → ℤ) : P {ω | failure p run j (good p kit run j) w (X ω)} = 0 := by
      exact le_antisymm (by simpa only [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hq)] using (hF w).2) bot_le
    simp only [hz, Finset.sum_const_zero]
    exact zero_le

/-- The probability of at least one coincidence violation in the last nine dates. -/
theorem next_cap_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {t : ℕ}
    (hd : 3 ≤ d) (hbase : 40 ≤ p.S.mBase) (ht : 0 < t) (z : Fin d → ℤ) (q : ℕ → ℝ)
    (hF : ∀ j < t, ∀ w : Fin d → ℤ,
      NullMeasurableSet {ω | failure p run j (good p kit run j) w (X ω)} P ∧
        P {ω | failure p run j (good p kit run j) w (X ω)} ≤ ENNReal.ofReal (q j))
    (hM : ∀ j < t, ∀ (A : Finset (Fin d → ℤ)) (k : ℕ), 1 ≤ k →
      ∫⁻ ω, (sepFailureCount p kit run j k A (X ω) : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (((A.card : ℝ) * q j) ^ k / k.factorial))
    (hI : ∀ j < t, t - 9 ≤ j → ∀ A : Finset (Fin d → ℤ),
      (∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * p.S.r t)) →
      (A.card : ℝ) * q j ≤ p.S.r j ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) :
    P {ω | ¬ capEvent p run t (fun j _ => good p kit run j) z (X ω)} ≤
      ENNReal.ofReal ((1 / 3) * Real.exp (-((p.S.m t : ℝ) ^ 2))) := by
  let R : ℕ := 3 ^ p.S.m t
  have hcast : (R : ℝ) = p.S.r t := by simp only [R, ScaleParameters.r, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨A, hA⟩ := exists_lattice_window z R (c := 59) (by norm_num)
  rw [hcast] at hA
  let J := Finset.Icc (t - 9) (t - 1)
  let E (j : ℕ) := {ω | 1 ≤ sepFailureCount p kit run j (p.S.capN (j + 8)) A (X ω)}
  have hsub : {ω | ¬ capEvent p run t (fun j _ => good p kit run j) z (X ω)} ⊆ ⋃ j ∈ J, E j := by
    intro ω hω
    change ¬ capEvent p run t (fun j _ => good p kit run j) z (X ω) at hω
    unfold capEvent at hω
    push Not at hω
    obtain ⟨j, hj, hj', h⟩ := hω
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      next_cap_witness A (fun w => (hA w).mpr) h⟩
  have hsmall : (J.card : ℝ) ≤ 9 := by
    have hn : J.card ≤ 9 := by dsimp [J]; rw [Nat.card_Icc]; omega
    exact_mod_cast hn
  have hfixed (j : ℕ) (hj : j ∈ J) : P (E j) ≤ ENNReal.ofReal (Real.exp (-(100 * (p.S.m t : ℝ) ^ 2))) := by
    have hj' := Finset.mem_Icc.mp hj
    have hjt : j < t := by omega
    have hreach (w : Fin d → ℤ) (hw : w ∈ A) :
        latticePoint w ∈ cube (latticePoint z) (61 * p.S.r t) := by
      have hOld := (hA w).mp hw
      have hr : 0 ≤ p.S.r t := by unfold ScaleParameters.r; positivity
      exact DriftLimit.cube_subset_cube _ (mul_le_mul_of_nonneg_right (by norm_num) hr) hOld
    exact next_cap_at_date hd hbase hjt hj'.1 A (q j) (hF j hjt)
      (hM j hjt A _ (capN_pos hd p.S (j + 8))) (hI j hjt hj'.1 A hreach)
  calc
    _ ≤ ∑ j ∈ J, P (E j) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ J, ENNReal.ofReal (Real.exp (-(100 * (p.S.m t : ℝ) ^ 2))) :=
      Finset.sum_le_sum hfixed
    _ ≤ _ := by
      have hb := (SeparatedProb.coincidence_exponents p.S hd hbase t (t - 1) (by omega) (by omega)).2.2
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)).trans hb)

end IsotropicDrift.Construction
