/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Same-colour marked boxes

The independence and counting argument of Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Independence in Section 15. The mark is measurable in its determining
region by H1 (Section 3), at the common level of the latest date. -/
theorem iIndepSet_marks {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {η α : ℝ} (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs)
    (m : ℕ) (U : ι → Set (PDE.Vec d)) (hopen : ∀ i, IsOpen (U i))
    {r : ℝ} (hr : (3 : ℝ) ^ m < r)
    (hsep : Pairwise fun i j => ∀ x ∈ U i, ∀ y ∈ U j, r ≤ dist x y)
    (M : ι → Set Ω) (hlocal : ∀ i, MeasurableSet[IsotropicDrift.fieldSigma a bs m (U i)] (M i)) :
    iIndepSet M P := by
  rw [iIndepSet_iff_meas_biInter (fun i => Foundations.fieldSigma_le henv m _ _ (hlocal i))]
  intro s
  exact (iIndep_iff _ P).mp (Foundations.iIndep_fieldSigma hscale m hr U hopen hsep)
    s (fun i hi => hlocal i)

open Classical in
/-- For one colour, Section 15. An outcome with more than k₀ marks
belongs to the event that all boxes in some subset of size k₀ + 1 are marked. -/
theorem measure_more_than_marks {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} (s : Finset ι) (M : ι → Set Ω) (hM : iIndepSet M P)
    (p : ℝ≥0∞) (hp : ∀ i ∈ s, P (M i) ≤ p) (k₀ : ℕ) :
    P {ω | k₀ < (s.filter (fun i => ω ∈ M i)).card} ≤ ((s.card : ℝ≥0∞) * p) ^ (k₀ + 1) := by
  classical
  let t := s.powersetCard (k₀ + 1)
  let E := fun u : Finset ι => ⋂ i ∈ u, M i
  have hsub : {ω | k₀ < (s.filter (fun i => ω ∈ M i)).card} ⊆ ⋃ u ∈ t, E u := by
    intro ω hω
    obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hω)
    refine Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.2 ⟨hus.trans (Finset.filter_subset _ _), huc⟩
    · exact Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => (Finset.mem_filter.1 (hus hi)).2
  calc
    _ ≤ ∑ u ∈ t, P (E u) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _u ∈ t, p ^ (k₀ + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hus, hcard⟩ := Finset.mem_powersetCard.1 hu
      change P (⋂ i ∈ u, M i) ≤ _
      rw [hM.meas_biInter]
      calc
        _ ≤ ∏ _i ∈ u, p := Finset.prod_le_prod fun i hi => hp i (hus hi)
        _ = _ := by rw [Finset.prod_const, hcard]
    _ = (t.card : ℝ≥0∞) * p ^ (k₀ + 1) := by simp
    _ ≤ _ := by
      dsimp only [t]
      rw [Finset.card_powersetCard, mul_pow, ← Nat.cast_pow]
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.choose_le_pow _ _)) _

open Classical in
/-- The two choices of the mark threshold in Section 15.
The per-box Markov bound and count are those in the paper.
There are at most 4^d colours. -/
theorem measure_marked_colours {d : ℕ} (hd : 3 ≤ d) {τ : ℝ} (hτ : τ ≤ 1)
    (B C : ℝ) (hC : 0 ≤ C) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ {Ω ι κ : Type*} [MeasurableSpace Ω]
      [DecidableEq ι] {P : Measure Ω} (D : ℝ), D₀ ≤ D →
      ∀ (colours : Finset κ) (boxes : κ → Finset ι) (M : κ → ι → Set Ω),
        colours.card ≤ 4 ^ d →
        (∀ c ∈ colours, ((boxes c).card : ℝ) ≤ B * D ^ ((d : ℝ) * τ / 8)) →
        (∀ c ∈ colours, iIndepSet (M c) P) →
        (∀ c ∈ colours, ∀ i ∈ boxes c, P (M c i) ≤ ENNReal.ofReal (C * D ^ (-(100000 * d : ℝ)))) →
        (P (⋃ c ∈ colours, {ω | ⌈(Real.log D)^2⌉₊ <
            ((boxes c).filter (fun i => ω ∈ M c i)).card}) ≤
          ENNReal.ofReal ((4 : ℝ) ^ d * Real.exp (-(Real.log D)^3))) ∧
        (P (⋃ c ∈ colours, {ω | 0 < ((boxes c).filter (fun i => ω ∈ M c i)).card}) ≤
          ENNReal.ofReal ((4 : ℝ) ^ d * D ^ (-(99999 * d : ℝ)))) := by
  refine ⟨max 1 (B * C), le_max_left _ _, ?_⟩
  intro Ω ι κ _ _ P D hD colours boxes M hc hcount hind hp
  have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (d : ℝ) * τ / 8 - 100000 * d ≤ -(99999 * d : ℝ) - 1 := by
    have h := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith only [h, hd']
  have hfactor (c : κ) (h : c ∈ colours) :
      ((boxes c).card : ℝ≥0∞) * ENNReal.ofReal (C * D ^ (-(100000 * d : ℝ))) ≤
        ENNReal.ofReal (D ^ (-(99999 * d : ℝ))) := by
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg ((boxes c).card))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (B * D ^ ((d : ℝ) * τ / 8)) * (C * D ^ (-(100000 * d : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcount c h) (by positivity)
      _ = (B * C) * D ^ ((d : ℝ) * τ / 8 - 100000 * d) := by
        rw [sub_eq_add_neg, Real.rpow_add hDpos]
        ring
      _ ≤ D * D ^ (-(99999 * d : ℝ) - 1) :=
        mul_le_mul ((le_max_right _ _).trans hD)
          (Real.rpow_le_rpow_of_exponent_le hD1 hpow) (Real.rpow_nonneg hDpos.le _) hDpos.le
      _ = _ := by rw [Real.rpow_sub hDpos, Real.rpow_one]; field_simp
  have hunion (k : ℕ) :
      P (⋃ c ∈ colours, {ω | k < ((boxes c).filter (fun i => ω ∈ M c i)).card}) ≤
        ENNReal.ofReal ((4 : ℝ) ^ d * (D ^ (-(99999 * d : ℝ))) ^ (k + 1)) := by
    calc
      _ ≤ ∑ c ∈ colours, P {ω | k < ((boxes c).filter (fun i => ω ∈ M c i)).card} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ colours, (ENNReal.ofReal (D ^ (-(99999 * d : ℝ)))) ^ (k + 1) := by
        apply Finset.sum_le_sum
        intro c h
        exact (measure_more_than_marks _ _ (hind c h) _ (hp c h) k).trans
          (pow_le_pow_left' (hfactor c h) _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (Real.rpow_nonneg hDpos.le _)]
        exact mul_le_mul_left (by exact_mod_cast hc) _
  refine ⟨(hunion _).trans ?_, by simpa only [Nat.zero_add, pow_one] using hunion 0⟩
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let k := ⌈(Real.log D) ^ 2⌉₊
  have hk : (Real.log D)^2 ≤ (k + 1 : ℝ) :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hlog := Real.log_nonneg hD1
  have hcoeff : (1 : ℝ) ≤ 99999 * d := by linarith only [hd']
  rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, Real.rpow_def_of_pos hDpos]
  apply Real.exp_le_exp.mpr
  calc
    _ = -(99999 * d) * ((↑(k + 1) : ℝ) * Real.log D) := by push_cast; ring
    _ ≤ -1 * ((↑(k + 1) : ℝ) * Real.log D) :=
      mul_le_mul_of_nonneg_right (neg_le_neg hcoeff) (by positivity)
    _ ≤ -1 * ((Real.log D)^2 * Real.log D) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hlog)
        (by norm_num)
    _ = _ := by ring

end IsotropicDrift.CoverProb
