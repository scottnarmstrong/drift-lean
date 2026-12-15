/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Graph node `l.drift#sum`

Section 6: with `b_{-1} = 0`, the telescoping sums of the increment moments give, for
`p ≥ 2d`,

* `E[X^p]^{1/p} ≤ 3pη` for `X = ‖b_m‖_{L̲^{2d}(z+□_{m+2})}`,
* `E[X^p]^{1/p} ≤ 3pη 3^{-αm}` for `X = ‖b_{m'} - b_m‖_{L̲^{2d}(z+□_m)}`.

The amplitude is `η lam`; the paper has `lam = 1`.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.DriftLimit

variable {d : ℕ}

private theorem graphNode_sum_increment {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (m : ℕ) (ω : Ω) : ∑ l ∈ Finset.range (m + 1), increment bs l ω = bs m ω := by
  induction m with
  | zero => simp [increment]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change bs m ω + (bs (m + 1) ω - bs m ω) = bs (m + 1) ω
    abel

private theorem graphNode_sum_increment_add {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (m n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range n, increment bs (m + j + 1) ω = bs (m + n) ω - bs m ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change bs (m + n) ω - bs m ω + (bs (m + n + 1) ω - bs (m + n) ω) = _
    abel

private theorem graphNode_driftCubeNorm_sum_le {ι : Type*} (hd : 0 < d)
    (z : Fin d → ℤ) (k : ℕ) (s : Finset ι) {f : ι → PDE.Vec d → PDE.Vec d}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    driftCubeNorm z k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, driftCubeNorm z k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 :=
      PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl
    simp [driftCubeNorm, avgLpNorm, hzero]
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : Measurable (∑ j ∈ s, f j) := by
      convert Finset.measurable_fun_sum s hfs using 1
      ext x i
      simp only [Finset.sum_apply]
    simp only [Finset.sum_insert hi]
    calc
      _ ≤ driftCubeNorm z k (f i) + driftCubeNorm z k (∑ j ∈ s, f j) :=
        eLpNorm_euclidean_add_le (exponent_one_le hd)
          (hf i (Finset.mem_insert_self i s)).aestronglyMeasurable
          hsum.aestronglyMeasurable
      _ ≤ _ := add_le_add_right (ih hfs) _

private theorem graphNode_moment_sum_le {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hd : 0 < d) (z : Fin d → ℤ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    {f : ι → Ω → PDE.Vec d → PDE.Vec d} (hf : ∀ i ∈ s, Measurable (Function.uncurry (f i))) :
    moment P p (fun ω => driftCubeNorm z k (∑ i ∈ s, f i ω)) ≤
      ∑ i ∈ s, moment P p (fun ω => driftCubeNorm z k (f i ω)) := by
  refine (moment_mono P (zero_le_one.trans hp) fun ω =>
    graphNode_driftCubeNorm_sum_le hd z k s
      (fun i hi => (hf i hi).comp measurable_prodMk_left)).trans ?_
  exact moment_finsetSum_le P hp s fun i hi => measurable_driftCubeNorm hd (hf i hi) z k

private theorem graphNode_geom_sum_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 _

private theorem graphNode_sum_ofReal_geom_le {x C B : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hC : 0 ≤ C) (hB : C * (1 - x)⁻¹ ≤ B) (n : ℕ) {F : ℕ → ℝ≥0∞}
    (hF : ∀ i ∈ Finset.range n, F i ≤ ENNReal.ofReal (C * x ^ i)) :
    ∑ i ∈ Finset.range n, F i ≤ ENNReal.ofReal B := by
  refine (Finset.sum_le_sum hF).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hC (pow_nonneg hx0 _)),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (graphNode_geom_sum_le hx0 hx1 n) hC).trans hB)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {lam η α : ℝ} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

/-- **`l.drift#sum`**, first sum (Section 6):
`E[‖b_m‖^p_{L̲^{2d}(z+□_{m+2})}]^{1/p} ≤ 3pη`. -/
theorem graphNode_l_drift_sum_level (hd : 0 < d) (hα : 1 < α)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (hA : 0 ≤ η * lam) {p : ℝ} (hp : 2 * (d : ℝ) ≤ p) (z : Fin d → ℤ) (m : ℕ) :
    moment P p (fun ω => driftCubeNorm z (m + 2) (bs m ω)) ≤
      ENNReal.ofReal (3 * p * (η * lam)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp₁ : 1 ≤ p := by linarith only [hd', hp]
  have hcoef : 0 ≤ 2 * p * (η * lam) := mul_nonneg (by linarith only [hp₁]) hA
  simp_rw [← graphNode_sum_increment bs m]
  refine (graphNode_moment_sum_le P hd z (m + 2) hp₁ _ (fun i _ =>
    measurable_increment henv.2 i)).trans ?_
  refine graphNode_sum_ofReal_geom_le (x := 1 / 3) (C := 2 * p * (η * lam)) (by norm_num)
    (by norm_num) hcoef (le_of_eq (by ring)) _ fun i hi => ?_
  have him : i ≤ m + 2 := by
    have := Finset.mem_range.mp hi
    omega
  refine (moment_increment_le_of_le hd henv hscale hA hp z him).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  rw [show ((1 : ℝ) / 3) ^ i = (3 : ℝ) ^ (-(i : ℝ)) by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hα.le

/-- **`l.drift#sum`**, second sum (Section 6): for `m' ≥ m`,
`E[‖b_{m'} - b_m‖^p_{L̲^{2d}(z+□_m)}]^{1/p} ≤ 3pη 3^{-αm}`. -/
theorem graphNode_l_drift_sum_increment (hd : 0 < d) (hα : 1 < α)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (hA : 0 ≤ η * lam) {p : ℝ} (hp : 2 * (d : ℝ) ≤ p) (z : Fin d → ℤ) {m m' : ℕ}
    (hmm' : m ≤ m') :
    moment P p (fun ω => driftCubeNorm z m (bs m' ω - bs m ω)) ≤
      ENNReal.ofReal (3 * p * (η * lam) * (3 : ℝ) ^ (-(α * m))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp₁ : 1 ≤ p := by linarith only [hd', hp]
  have hT : 0 < (3 : ℝ) ^ (-(α * m)) := Real.rpow_pos_of_pos (by norm_num) _
  have hcoef : 0 ≤ 2 * p * (η * lam * (3 : ℝ) ^ (-(α * m))) :=
    mul_nonneg (by linarith only [hp₁]) (mul_nonneg hA hT.le)
  let x : ℝ := (3 : ℝ) ^ (-(1 / 2) : ℝ)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hsq : x ^ 2 = 1 / 3 := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hx35 : x ≤ 3 / 5 :=
    (abs_le_of_sq_le_sq' (b := (3 / 5 : ℝ)) (by rw [hsq]; norm_num) (by norm_num)).2
  have hx1 : x < 1 := by linarith only [hx35]
  simp_rw [← graphNode_sum_increment_add bs m n]
  refine (graphNode_moment_sum_le P hd z m hp₁ _ (fun j _ =>
    measurable_increment henv.2 (m + j + 1))).trans ?_
  refine graphNode_sum_ofReal_geom_le (x := x)
    (C := 2 * p * (η * lam * (3 : ℝ) ^ (-(α * m))) * x) hx0 hx1 (mul_nonneg hcoef hx0) ?_ _
    fun j _ => ?_
  · have hq : x * (1 - x)⁻¹ ≤ 3 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hx1)]
      linarith only [hx35]
    have h := mul_le_mul_of_nonneg_left hq hcoef
    rw [mul_assoc]
    exact h.trans (le_of_eq (by ring))
  refine (moment_increment_le_of_add hd henv hscale hA hp₁ z m (j + 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (2 * p * (η * lam * (3 : ℝ) ^ (-(α * m)))) x, ← pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  dsimp [x]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith only [hα]

end IsotropicDrift.GraphNodes

end
