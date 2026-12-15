/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.GenerationMajorant
public import IsotropicDrift.Foundations.Poincare.GenerationTesting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fin.Embedding

/-!
# Moment of the marker in the triangular expansion

For `e.annular.9` in Section 4 of an earlier version, the ratio of two exponential generation weights
is an exponential in the intermediate mass. The same marker that dominates
the current expansion has a small moment on every correction ball.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d N : ℕ}

/-- Total weight of the generations strictly before a date. -/
@[expose] noncomputable def generationPrefixMass (v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, v j

/-- Exponential of the negative tail mass, including the mass of the date. -/
@[expose] noncomputable def generationWeight (a : ℝ) (v : ℕ → ℝ) (k : Fin N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * (generationPrefixMass v N - generationPrefixMass v k)))

private theorem generationPrefixMass_succ (v : ℕ → ℝ) (k : ℕ) :
    generationPrefixMass v (k + 1) = generationPrefixMass v k + v k := Finset.sum_range_succ v k

private theorem generationPrefixMass_monotone (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) :
    Monotone (generationPrefixMass v) := fun _ _ hk =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun j _ _ => hv j)

/-- The exponential weights lie between the terminal lower bound and one. -/
theorem generationWeight_bounds {a : ℝ} (ha : 0 ≤ a) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) {V : ℝ} (hV : (∑ j ∈ Finset.range N, v j) ≤ V) (k : Fin N) :
    ENNReal.ofReal (Real.exp (-a * V)) ≤ generationWeight a v k ∧
      generationWeight a v k ≤ 1 := by
  have hmono := generationPrefixMass_monotone v hv
  have hk : 0 ≤ generationPrefixMass v k := Finset.sum_nonneg fun j _ => hv j
  have htail : 0 ≤ generationPrefixMass v N - generationPrefixMass v k :=
    sub_nonneg.mpr (hmono k.isLt.le)
  rw [generationWeight, ← ENNReal.ofReal_one, ← Real.exp_zero]
  constructor
  · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have he : generationPrefixMass v N - generationPrefixMass v k ≤ V := (sub_le_self _ hk).trans hV
    exact mul_le_mul_of_nonpos_left he (neg_nonpos.mpr ha)
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha) htail))

/-- A generation weight is positive, including if the corresponding date is empty. -/
theorem generationWeight_pos (a : ℝ) (v : ℕ → ℝ) (k : Fin N) :
    0 < generationWeight a v k := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private theorem generationWeight_ratio (a : ℝ) (v : ℕ → ℝ) (j k : Fin N) :
    generationWeight a v j / generationWeight a v k =
      ENNReal.ofReal (Real.exp (-a * (generationPrefixMass v k - generationPrefixMass v j))) := by
  unfold generationWeight
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  ring

private theorem right_endpoint_sum_mul_le (a : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    a * (∑ j ∈ Finset.range k, v j * Real.exp (-a * (generationPrefixMass v k - generationPrefixMass v j))) ≤
      1 - Real.exp (-a * generationPrefixMass v k) := by
  induction k with
  | zero => simp [generationPrefixMass]
  | succ k ih =>
    rw [Finset.sum_range_succ, generationPrefixMass_succ, add_sub_cancel_left]
    have he :
        (∑ j ∈ Finset.range k, v j * Real.exp (-a * (generationPrefixMass v k + v k - generationPrefixMass v j))) =
          (∑ j ∈ Finset.range k, v j * Real.exp (-a * (generationPrefixMass v k - generationPrefixMass v j))) *
            Real.exp (-a * v k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show -a * (generationPrefixMass v k + v k - generationPrefixMass v j) =
        -a * (generationPrefixMass v k - generationPrefixMass v j) + -a * v k by ring, Real.exp_add, mul_assoc]
    have hself := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * v k))
      (Real.exp_nonneg (-a * v k))
    rw [add_mul, one_mul, ← Real.exp_add, show a * v k + -a * v k = 0 by ring, Real.exp_zero] at hself
    have hsum := mul_le_mul_of_nonneg_right ih (Real.exp_nonneg (-a * v k))
    rw [sub_mul, one_mul, mul_assoc] at hsum
    rw [he, mul_add, ← mul_assoc a _ (Real.exp (-a * v k)), ← mul_assoc a (v k), show -a * (generationPrefixMass v k + v k) =
      -a * generationPrefixMass v k + -a * v k by ring, Real.exp_add]
    linarith only [hself, hsum]

private theorem sum_filter_finVals {β : Type*} [AddCommMonoid β]
    (k : Fin N) (f : ℕ → β) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), f j) =
      ∑ j ∈ Finset.range k, f j := by
  let e := Fin.castLEEmb k.isLt.le
  have he : Finset.univ.filter (fun j : Fin N => j < k) = (Finset.univ : Finset (Fin k)).map e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.lt_def]
    constructor
    · intro h
      exact ⟨⟨j, h⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [he, Finset.sum_map]
  exact Fin.sum_univ_eq_sum_range f k

/-- The marker in the current expansion has the uniform moment from
`e.annular.9`. For a ball of date `k`, use its normalized restricted volume
as the measure and the truncated packing masses for the younger supports. -/
theorem lintegral_generationMarker_rpow_le (μ : Measure (Vec d))
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (U : Fin N → Set (Vec d)) (hU : ∀ j, MeasurableSet (U j)) (k : Fin N)
    (hvol : ∀ j < k, μ (U j) ≤ ENNReal.ofReal (v j)) :
    (∫⁻ x, generationMarker U (generationWeight a v) k x ^ r ∂μ) ≤
      ENNReal.ofReal ((r * a)⁻¹) := by
  classical
  let J := Finset.univ.filter fun j : Fin N => j < k
  let e : ℕ → ℝ := fun j => Real.exp (-(r * a) * (generationPrefixMass v k - generationPrefixMass v j))
  let f := fun j : Fin N => (U j).indicator (fun _ => ENNReal.ofReal (e j))
  have hratio (j : Fin N) :
      (generationWeight a v j / generationWeight a v k) ^ r = ENNReal.ofReal (e j) := by
    rw [generationWeight_ratio, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hr.le,
      ← Real.exp_mul]
    dsimp only [e]
    congr 2
    ring
  have hpt (x : Vec d) : generationMarker U (generationWeight a v) k x ^ r ≤
      ∑ j ∈ J, f j x := by
    unfold generationMarker
    let s := Finset.univ.filter fun j : Fin N => j < k ∧ x ∈ U j
    change (s.sup (fun j => generationWeight a v j / generationWeight a v k)) ^ r ≤ _
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup s hs
        (fun j => generationWeight a v j / generationWeight a v k)
      obtain ⟨hjk, hxj⟩ := (Finset.mem_filter.mp hj).2
      rw [he, hratio, ← show f j x = ENNReal.ofReal (e j) from indicator_of_mem hxj _]
      exact Finset.single_le_sum (f := fun i => f i x) (fun _ _ => zero_le) (by simp [J, hjk])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty, bot_eq_zero,
        ENNReal.zero_rpow_of_pos hr]
      exact zero_le
  have hsum :
      (∑ j ∈ J, ENNReal.ofReal (v j * e j)) =
        ENNReal.ofReal (∑ j ∈ Finset.range k, v j * e j) := by
    have hn (j : Fin N) (_ : j ∈ J) : 0 ≤ v j * e j :=
      mul_nonneg (hv j) (Real.exp_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg hn]
    congr 1
    exact sum_filter_finVals k (fun j => v j * e j)
  calc
    _ ≤ ∫⁻ x, ∑ j ∈ J, f j x ∂μ := lintegral_mono hpt
    _ = ∑ j ∈ J, ∫⁻ x, f j x ∂μ :=
      lintegral_finsetSum J (fun j _ => measurable_const.indicator (hU j))
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (v j * e j) := by
      apply Finset.sum_le_sum
      intro j hj
      dsimp only [f]
      rw [lintegral_indicator (hU j), lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_mul (hv j), mul_comm (ENNReal.ofReal (v j))]
      exact mul_le_mul_right (hvol j (Finset.mem_filter.mp hj).2) _
    _ ≤ _ := by
      rw [hsum]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div, le_div_iff₀ (mul_pos hr ha), mul_comm]
      exact (right_endpoint_sum_mul_le (r * a) v k).trans (sub_le_self _ (Real.exp_nonneg _))

/-- On the normalized double, the multiplier norm is at most
`((r * a)⁻¹) ^ (1 / r)`, the small factor used in (annular.10). -/
theorem momentNorm_generationMarker_on_ball_le
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (U : Fin N → Set (Vec d)) (hU : ∀ j, MeasurableSet (U j)) (k : Fin N)
    (z : Vec d) {R : ℝ} (hR : 0 < R)
    (hvol : ∀ j < k, volume (euclideanBall z R ∩ U j) ≤
      ENNReal.ofReal (v j) * volume (euclideanBall z R)) :
    momentNorm (normalizedVolumeOn (euclideanBall z R)) r
      (generationMarker U (generationWeight a v) k) ≤
      ENNReal.ofReal ((r * a)⁻¹) ^ (1 / r) := by
  let B := euclideanBall z R
  have hBpos := volume_euclideanBall_pos z hR
  have hBfin := volume_euclideanBall_ne_top z hR.le
  have hnorm (j : Fin N) (hj : j < k) :
      normalizedVolumeOn B (U j) ≤ ENNReal.ofReal (v j) := by
    unfold normalizedVolumeOn volumeOn
    rw [Measure.smul_apply, Measure.restrict_apply (hU j), smul_eq_mul, inter_comm]
    have h' := mul_le_mul_right (hvol j hj) (volume B)⁻¹
    have he : (volume B)⁻¹ * (ENNReal.ofReal (v j) * volume B) = ENNReal.ofReal (v j) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hBpos.ne' hBfin, mul_one]
    rw [he] at h'
    exact h'
  exact ENNReal.rpow_le_rpow (lintegral_generationMarker_rpow_le _ ha hr v hv U hU k hnorm)
    (one_div_nonneg.mpr hr.le)

end IsotropicDrift.Foundations.Poincare
