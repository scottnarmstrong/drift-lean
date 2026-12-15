/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A weight which is integrable on none of countably many sets

Given countably many measurable subsets of `ℝ^d`, `d ≥ 1`, there is one finite measurable weight
`g ≥ 1` which fails to be integrable on each of them that has positive measure. It is used to
make local integrals of a field blind to the part of the field inside a given set, in the case
of a realization space whose coefficients need not be locally bounded (`Λ ≤ 0`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- A set of positive measure has measurable subsets of positive measure which are as small as
one wishes (`d ≥ 1`). -/
private theorem blackwell_exists_small_subset (hd : 0 < d) {S : Set (PDE.Vec d)}
    (hS : MeasurableSet S) (h0 : volume S ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T ⊆ S, MeasurableSet T ∧ volume T ≠ 0 ∧ volume T ≤ ENNReal.ofReal ε := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hr : 0 < ε / 2 := by positivity
  have hcover : S ⊆ ⋃ n : ℕ, S ∩ Metric.ball (TopologicalSpace.denseSeq (PDE.Vec d) n) (ε / 2) := by
    intro x hx
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (PDE.Vec d)).exists_dist_lt x hr
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      volume (S ∩ Metric.ball (TopologicalSpace.denseSeq (PDE.Vec d) n) (ε / 2)) ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (measure_mono_null hcover (measure_iUnion_null h))
  refine ⟨_, inter_subset_left, hS.inter measurableSet_ball, hn, ?_⟩
  refine (measure_mono inter_subset_right).trans ?_
  rw [Real.volume_pi_ball _ hr, Fintype.card_fin, mul_div_cancel₀ _ (two_ne_zero)]
  exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one hε.le hε1 hd.ne')

/-- For countably many measurable sets there is a measurable weight `g ≥ 1` which is not
integrable on any of those of positive measure (`d ≥ 1`). -/
theorem blackwell_exists_rough_weight (hd : 0 < d) {ι : Type*} [Countable ι]
    (S : ι → Set (PDE.Vec d)) (hS : ∀ i, MeasurableSet (S i)) :
    ∃ g : PDE.Vec d → ℝ, Measurable g ∧ (∀ x, 1 ≤ g x) ∧
      ∀ i, volume (S i) ≠ 0 → ¬ IntegrableOn g (S i) volume := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, measurable_const, fun _ => le_rfl, fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hchoice : ∀ p : ℕ, ∃ T : Set (PDE.Vec d), MeasurableSet T ∧
      volume T ≤ ENNReal.ofReal ((1 / 2) ^ p) ∧ (T.Nonempty → volume T ≠ 0) ∧
      (volume (S (e p.unpair.1)) ≠ 0 → T ⊆ S (e p.unpair.1) ∧ volume T ≠ 0) := by
    intro p
    by_cases h : volume (S (e p.unpair.1)) = 0
    · exact ⟨∅, MeasurableSet.empty, by simp, fun h' => absurd h' not_nonempty_empty,
        fun h' => absurd h h'⟩
    · obtain ⟨T, hTS, hT, hT0, hTε⟩ := blackwell_exists_small_subset hd (hS _) h
        (ε := (1 / 2) ^ p) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact ⟨T, hT, hTε, fun _ => hT0, fun _ => ⟨hTS, hT0⟩⟩
  choose T hTm hTε hTpos hTS using hchoice
  have hfin : ∀ p, volume (T p) ≠ ∞ := fun p =>
    ((hTε p).trans_lt ENNReal.ofReal_lt_top).ne
  let term : ℕ → PDE.Vec d → ℝ≥0∞ := fun p => (T p).indicator fun _ => (volume (T p))⁻¹
  have hterm : ∀ p, Measurable (term p) := fun p => measurable_const.indicator (hTm p)
  let G : PDE.Vec d → ℝ≥0∞ := fun x => ∑' p, term p x
  have hG : Measurable G := Measurable.tsum hterm
  have hsum : ∑' p, volume (T p) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hTε)
    have hs : Summable fun p : ℕ => (1 / 2 : ℝ) ^ p := summable_geometric_two
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), G x ≠ ∞ := by
    have h := measure_limsup_cofinite_eq_zero (μ := (volume : Measure (PDE.Vec d))) hsum
    refine (measure_eq_zero_iff_ae_notMem.mp h).mono fun x hx => ?_
    have hx' : {p | x ∈ T p}.Finite := by
      rw [cofinite.limsup_set_eq] at hx
      exact not_infinite.mp hx
    change ∑' p, term p x ≠ ∞
    have hvanish : ∀ p ∉ hx'.toFinset, term p x = 0 := fun p hp =>
      indicator_of_notMem (s := T p) (a := x) (fun h => hp (hx'.mem_toFinset.mpr h))
        (fun _ => (volume (T p))⁻¹)
    rw [tsum_eq_sum (f := fun p => term p x) (s := hx'.toFinset) hvanish]
    refine ENNReal.sum_ne_top.mpr fun p hp => ?_
    have hxp : x ∈ T p := hx'.mem_toFinset.mp hp
    change (T p).indicator (fun _ => (volume (T p))⁻¹) x ≠ ∞
    rw [indicator_of_mem hxp]
    exact ENNReal.inv_ne_top.mpr (hTpos p ⟨x, hxp⟩)
  refine ⟨fun x => 1 + (G x).toReal, measurable_const.add hG.ennreal_toReal,
    fun x => le_add_of_nonneg_right ENNReal.toReal_nonneg, fun i hi hint => ?_⟩
  obtain ⟨n, rfl⟩ := he i
  have htop : ∫⁻ x in S (e n), G x = ∞ := by
    have hpair : ∀ j : ℕ, ∫⁻ x in S (e n), term (Nat.pair n j) x = 1 := by
      intro j
      have hn : (Nat.pair n j).unpair.1 = n := by rw [Nat.unpair_pair]
      obtain ⟨hsub, hpos⟩ := hTS (Nat.pair n j) (by rw [hn]; exact hi)
      rw [hn] at hsub
      rw [lintegral_indicator_const (hTm _), Measure.restrict_apply (hTm _),
        inter_eq_left.mpr hsub, ENNReal.inv_mul_cancel hpos (hfin _)]
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = ∑' j : ℕ, ∫⁻ x in S (e n), term (Nat.pair n j) x :=
          tsum_congr fun j => (hpair j).symm
      _ = ∫⁻ x in S (e n), ∑' j : ℕ, term (Nat.pair n j) x :=
          (lintegral_tsum fun j => (hterm _).aemeasurable).symm
      _ ≤ ∫⁻ x in S (e n), G x :=
          lintegral_mono fun x => ENNReal.tsum_comp_le_tsum_of_injective
            (fun j k h => (Nat.pair_eq_pair.mp h).2) (fun p => term p x)
  have hle : ∫⁻ x in S (e n), G x ≤ ∫⁻ x in S (e n), ENNReal.ofReal (1 + (G x).toReal) := by
    refine lintegral_mono_ae ((ae_restrict_of_ae hae).mono fun x hx => ?_)
    calc G x = ENNReal.ofReal (G x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ ≤ ENNReal.ofReal (1 + (G x).toReal) :=
          ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  rw [htop, top_le_iff] at hle
  exact hint.lintegral_lt_top.ne hle

end IsotropicDrift.Foundations

end
