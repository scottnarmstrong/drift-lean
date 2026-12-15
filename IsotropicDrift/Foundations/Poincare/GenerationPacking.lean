/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallMaximalStrongMoment

/-!
# Generation packing for the exterior current estimate

This formalizes the disjoint large subsets following `e.annular.5` and the
maximal-function packing inequality `e.annular.6`, also used for the annular Poincaré estimates in
the proof of (E.1).
-/

public section

open Set MeasureTheory
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d N : ℕ} {ι : Type*} [Fintype ι]

/-- The part of a generation's set outside all strictly younger generations. -/
@[expose] def retainedPart (B : ι → Set (Vec d)) (date : ι → Fin N) (i : ι) :
    Set (Vec d) :=
  B i \ ⋃ j : {j : ι // date j < date i}, B j.1

omit [Fintype ι] in
/-- Removing all younger sets makes the retained parts pairwise disjoint. -/
theorem pairwise_disjoint_retainedPart (B : ι → Set (Vec d)) (date : ι → Fin N)
    (hdisj : ∀ i j, i ≠ j → date i = date j → Disjoint (B i) (B j)) :
    Pairwise (Disjoint on retainedPart B date) := by
  intro i j hij
  obtain h | h | h := lt_trichotomy (date i) (date j)
  · exact Set.disjoint_left.mpr fun x hx hy => hy.2 (mem_iUnion.mpr ⟨⟨i, h⟩, hx.1⟩)
  · exact (hdisj i j hij h).mono sdiff_subset sdiff_subset
  · exact Set.disjoint_left.mpr fun x hx hy => hx.2 (mem_iUnion.mpr ⟨⟨j, h⟩, hy.1⟩)

/-- A bound on the total younger volume inside each set yields a lower bound
for its retained part. The statement uses the literal union at each date. -/
theorem measure_retainedPart_ge {B : ι → Set (Vec d)} (hB : ∀ i, MeasurableSet (B i))
    (date : ι → Fin N) {v : Fin N → ℝ≥0∞} (hv : ∑ k, v k ≤ 1 / 2)
    (hinter : ∀ i k, k < date i →
      volume (B i ∩ ⋃ j : {j : ι // date j = k}, B j.1) ≤ v k * volume (B i))
    (i : ι) (hfin : volume (B i) ≠ ∞) : volume (B i) / 2 ≤ volume (retainedPart B date i) := by
  classical
  let T : Set (Vec d) := ⋃ j : {j : ι // date j < date i}, B j.1
  let Y (k : Fin N) := B i ∩ ⋃ j : {j : ι // date j = k}, B j.1
  have hT : MeasurableSet T := MeasurableSet.iUnion fun j => hB j.1
  have hcov : B i ∩ T ⊆ ⋃ k : {k : Fin N // k < date i}, Y k.1 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx.2
    exact mem_iUnion.mpr ⟨⟨date j.1, j.2⟩, hx.1, mem_iUnion.mpr ⟨⟨j.1, rfl⟩, hj⟩⟩
  have hinter' : volume (B i ∩ T) ≤ volume (B i) / 2 := by
    calc
      _ ≤ ∑ k : {k : Fin N // k < date i}, volume (Y k.1) :=
        (measure_mono hcov).trans (by
          simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume)
            fun k : {k : Fin N // k < date i} => Y k.1))
      _ ≤ ∑ k : {k : Fin N // k < date i}, v k.1 * volume (B i) :=
        Finset.sum_le_sum fun k _ => hinter i k.1 k.2
      _ ≤ ∑ k : Fin N, v k * volume (B i) := by
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun k : Fin N => k < date i) (fun k => v k * volume (B i))]
        exact le_self_add
      _ ≤ _ := by
        rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm (volume (B i)), ← one_div]
        exact mul_le_mul_left hv _
  have hex := measure_sdiff_add_inter (μ := (volume : Measure (Vec d))) (B i) hT
  have hhalf : volume (B i) / 2 + volume (B i) / 2 = volume (B i) :=
    ENNReal.add_halves _
  have hle : volume (B i) / 2 + volume (B i) / 2 ≤
      volume (B i \ T) + volume (B i) / 2 := by
    rw [hhalf]
    exact hex.ge.trans (add_le_add le_rfl hinter')
  have hHalfFin : volume (B i) / 2 ≠ ∞ :=
    ENNReal.div_ne_top hfin (by norm_num)
  exact (ENNReal.add_le_add_iff_right hHalfFin).mp hle

/-- The maximal-function packing inequality in the powered form of
`e.annular.6`. Taking the function to be `|f|^s` and `a = t/s` gives
the stated sum of local Lˢ averages to power t. -/
theorem sum_ball_average_rpow_le_of_retainedPart (z : ι → Vec d) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (date : ι → Fin N)
    (hdisj : ∀ i j, i ≠ j → date i = date j →
      Disjoint (euclideanBall (z i) (r i)) (euclideanBall (z j) (r j)))
    {v : Fin N → ℝ≥0∞} (hv : ∑ k, v k ≤ 1 / 2)
    (hinter : ∀ i k, k < date i →
      volume (euclideanBall (z i) (r i) ∩
        ⋃ j : {j : ι // date j = k}, euclideanBall (z j.1) (r j.1)) ≤
          v k * volume (euclideanBall (z i) (r i)))
    (b : Vec d → ℝ) {a : ℝ} (ha : 1 < a) (hb : MemLp b (ENNReal.ofReal a) volume) :
    (∑ i, volume (euclideanBall (z i) (r i)) *
      ((volume (euclideanBall (z i) (r i)))⁻¹ *
        ∫⁻ y in euclideanBall (z i) (r i), ENNReal.ofReal |b y|) ^ a) ≤
      2 * ENNReal.ofReal ((2 : ℝ) ^ a * (3 : ℝ) ^ d * a / (a - 1)) *
        ∫⁻ x, ENNReal.ofReal (|b x| ^ a) := by
  let B (i : ι) := euclideanBall (z i) (r i)
  let S := retainedPart B date
  let M := fun x => (uncenteredBallMaximal b x) ^ a
  let A (i : ι) := (volume (B i))⁻¹ * ∫⁻ y in B i, ENNReal.ofReal |b y|
  have hB (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hS (i : ι) : MeasurableSet (S i) :=
    (hB i).diff (MeasurableSet.iUnion fun j => hB j.1)
  have hp : Pairwise (Disjoint on S) := pairwise_disjoint_retainedPart B date hdisj
  have hsmall (i : ι) : volume (B i) ≤ 2 * volume (S i) := by
    have h := measure_retainedPart_ge hB date hv hinter i (volume_euclideanBall_ne_top _ (hr i).le)
    have h' := add_le_add h h
    rw [ENNReal.add_halves, ← two_mul] at h'
    exact h'
  have hpt (i : ι) : volume (B i) * A i ^ a ≤ 2 * ∫⁻ x in S i, M x := by
    calc
      _ ≤ (2 * volume (S i)) * A i ^ a := mul_le_mul_left (hsmall i) _
      _ = 2 * ∫⁻ _ in S i, A i ^ a := by rw [lintegral_const, Measure.restrict_apply_univ]; ac_rfl
      _ ≤ _ := by
        apply mul_le_mul_right
        apply setLIntegral_mono' (hS i)
        intro x hx
        exact ENNReal.rpow_le_rpow
          (lintegralAverage_le_uncenteredBallMaximal b (hr i) hx.1)
          (zero_lt_one.trans ha).le
  change (∑ i, volume (B i) * A i ^ a) ≤ _
  calc
    _ ≤ ∑ i, 2 * ∫⁻ x in S i, M x := Finset.sum_le_sum fun i _ => hpt i
    _ ≤ 2 * ∫⁻ x, M x := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_right
      have he := lintegral_iUnion (μ := volume) (fun i => hS i) hp M
      rw [tsum_fintype] at he
      exact he.ge.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (lintegral_rpow_uncenteredBallMaximal_le b ha hb) _

end IsotropicDrift.Foundations.Poincare
