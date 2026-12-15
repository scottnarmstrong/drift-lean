/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Small positive superlevel sets

The truncation near the essential supremum in the comparison step of Lemma `l.rough`(i).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.RoughDrift

private theorem exists_measure_lt_of_antitone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s : ℕ → Set X} (hs : ∀ n, NullMeasurableSet (s n) μ)
    (hmono : Antitone s) (hzero : μ (⋂ n, s n) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n, μ (s n) < ε := by
  have h := tendsto_measure_iInter_atTop hs hmono ⟨0, (measure_lt_top μ _).ne⟩
  rw [hzero] at h
  exact (h.eventually (gt_mem_nhds hε)).exists

/-- If level sets have zero mass on `E`, every positive superlevel on `E`
contains a smaller positive superlevel of arbitrarily small measure. -/
theorem exists_small_pos_superlevel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : X → ℝ} (hu : AEMeasurable u μ)
    {E : Set X} (hE : NullMeasurableSet E μ)
    (hlevel : ∀ c : ℝ, ∀ᵐ x ∂μ, u x = c → x ∉ E)
    {M : ℝ} (hM : 0 < μ {x | M < u x ∧ x ∈ E})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : ℝ, M ≤ t ∧ 0 < μ {x | t < u x ∧ x ∈ E} ∧
      μ {x | t < u x ∧ x ∈ E} < ε := by
  let S : ℝ → Set X := fun t => {x | t < u x ∧ x ∈ E}
  have hS (t : ℝ) : NullMeasurableSet (S t) μ :=
    (nullMeasurableSet_lt aemeasurable_const hu).inter hE
  have hanti : Antitone S := fun _ _ h _ hx => ⟨h.trans_lt hx.1, hx.2⟩
  let A : Set ℝ := {t | 0 < μ (S t)}
  have hMA : M ∈ A := hM
  by_cases hb : BddAbove A
  · let m := sSup A
    have hmM : M ≤ m := le_csSup hb hMA
    have hupper : ∀ᵐ x ∂μ, x ∈ E → u x ≤ m := by
      have hzero (n : ℕ) : μ (S (m + 1 / ((n : ℝ) + 1))) = 0 := by
        by_contra hne
        have hmem : m + 1 / ((n : ℝ) + 1) ∈ A := pos_iff_ne_zero.mpr hne
        have hle := le_csSup hb hmem
        change _ ≤ m at hle
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have habove (n : ℕ) : ∀ᵐ x ∂μ, x ∉ S (m + 1 / ((n : ℝ) + 1)) := by
        rw [ae_iff, show {x | ¬x ∉ S (m + 1 / ((n : ℝ) + 1))} =
          S (m + 1 / ((n : ℝ) + 1)) by simp]
        exact hzero n
      filter_upwards [ae_all_iff.mpr habove] with x hx hxE
      have hlim : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
        have hh : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
        simpa only [add_zero] using hh.add tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto' hlim fun n => le_of_not_gt fun hn => hx n ⟨hn, hxE⟩
    let t : ℕ → ℝ := fun n => max M (m - 1 / ((n : ℝ) + 1))
    have hmono : Monotone t := by
      intro i j hij
      dsimp only [t]
      apply max_le_max_left
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    have hlim : Tendsto t atTop (𝓝 m) := by
      have hM' : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
      have hm' : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
      simpa only [t, sub_zero, max_eq_right hmM] using
        hM'.max (hm'.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    have hpos (n : ℕ) : 0 < μ (S (t n)) := by
      by_cases ht : m - 1 / ((n : ℝ) + 1) ≤ M
      · simpa only [t, max_eq_left ht] using hM
      · have hlt : t n < m := by
          rw [show t n = _ from max_eq_right (le_of_not_ge ht)]
          exact sub_lt_self m (by positivity)
        obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup ⟨M, hMA⟩ hlt
        exact (show 0 < μ (S y) from hy).trans_le (measure_mono (hanti hty.le))
    have hnull : μ (⋂ n, S (t n)) = 0 := by
      have h : ∀ᵐ x ∂μ, x ∉ ⋂ n, S (t n) := by
        filter_upwards [hupper, hlevel m] with x hx hl hin
        have hall (n : ℕ) : t n < u x ∧ x ∈ E := Set.mem_iInter.mp hin n
        have hxE := (hall 0).2
        have hmu : m ≤ u x := le_of_tendsto' hlim fun n => (hall n).1.le
        exact hl (le_antisymm (hx hxE) hmu) hxE
      simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using h
    obtain ⟨n, hn⟩ := exists_measure_lt_of_antitone (fun n => hS (t n))
      (hanti.comp_monotone hmono) hnull hε
    exact ⟨t n, le_max_left _ _, hpos n, hn⟩
  · let t : ℕ → ℝ := fun n => M + n
    have hmono : Monotone t := fun _ _ hij => add_le_add_right (Nat.cast_le.mpr hij) M
    have hpos (n : ℕ) : 0 < μ (S (t n)) := by
      obtain ⟨y, hy, hty⟩ := not_bddAbove_iff.mp hb (t n)
      exact (show 0 < μ (S y) from hy).trans_le (measure_mono (hanti hty.le))
    have hnull : μ (⋂ n, S (t n)) = 0 := by
      have hempty : (⋂ n, S (t n)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_gt (u x - M)
        have h := (show x ∈ S (t n) from Set.mem_iInter.mp hx n).1
        change M + (n : ℝ) < u x at h
        linarith
      rw [hempty, measure_empty]
    obtain ⟨n, hn⟩ := exists_measure_lt_of_antitone (fun n => hS (t n))
      (hanti.comp_monotone hmono) hnull hε
    exact ⟨t n, le_add_of_nonneg_right (Nat.cast_nonneg n), hpos n, hn⟩

end IsotropicDrift.Foundations.RoughDrift
