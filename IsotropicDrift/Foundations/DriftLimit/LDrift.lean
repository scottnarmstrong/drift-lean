/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import IsotropicDrift.Foundations.Gamma.Moments
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The drift on integer cubes (Section 6, Lemma l.drift) -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace IsotropicDrift.DriftLimit

variable {d : ℕ}

private theorem sum_increment_eq {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) (ω : Ω) :
    ∑ l ∈ Finset.range (m + 1), increment bs l ω = bs m ω := by
  induction m with
  | zero => simp [increment]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change bs m ω + (bs (m + 1) ω - bs m ω) = bs (m + 1) ω
    abel

private theorem sum_increment_add_eq {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (m n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range n, increment bs (m + j + 1) ω = bs (m + n) ω - bs m ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change bs (m + n) ω - bs m ω + (bs (m + n + 1) ω - bs (m + n) ω) = _
    abel

private theorem driftCubeNorm_sum_le {ι : Type*} (hd : 0 < d)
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

private theorem moment_driftCubeNorm_sum_le {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hd : 0 < d) (z : Fin d → ℤ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    {f : ι → Ω → PDE.Vec d → PDE.Vec d} (hf : ∀ i ∈ s, Measurable (Function.uncurry (f i))) :
    moment P p (fun ω => driftCubeNorm z k (∑ i ∈ s, f i ω)) ≤
      ∑ i ∈ s, moment P p (fun ω => driftCubeNorm z k (f i ω)) := by
  refine (moment_mono P (zero_le_one.trans hp) fun ω =>
    driftCubeNorm_sum_le hd z k s (fun i hi => (hf i hi).comp measurable_prodMk_left)).trans ?_
  exact moment_finsetSum_le P hp s fun i hi => measurable_driftCubeNorm hd (hf i hi) z k

private noncomputable def decayRatio : ℝ := (3 : ℝ) ^ (-(1 / 2) : ℝ)

private theorem decayRatio_nonneg : 0 ≤ decayRatio := Real.rpow_nonneg (by norm_num) _

private theorem decayRatio_lt_one : decayRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem decay_le_geometric {β : ℝ} (hβ : β ≤ -(1 / 2)) (j : ℕ) :
    (3 : ℝ) ^ (β * j) ≤ decayRatio ^ j := by
  rw [decayRatio, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))

private theorem sum_geometric_bound (n : ℕ) (j : ℕ → ℕ) (hj : ∀ i, i ≤ j i)
    {A : ℝ} (hA : 0 ≤ A) :
    (∑ i ∈ Finset.range n, ENNReal.ofReal (A * decayRatio ^ j i)) ≤
      ENNReal.ofReal (A * (1 - decayRatio)⁻¹) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (A * decayRatio ^ i) :=
      Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one decayRatio_nonneg decayRatio_lt_one.le (hj i)) hA)
    _ = ENNReal.ofReal (A * ∑ i ∈ Finset.range n, decayRatio ^ i) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => mul_nonneg hA (pow_nonneg decayRatio_nonneg _)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by rw [← tsum_geometric_of_lt_one decayRatio_nonneg decayRatio_lt_one]
          exact (summable_geometric_of_lt_one decayRatio_nonneg decayRatio_lt_one).sum_le_tsum _
            fun i _ => pow_nonneg decayRatio_nonneg _) hA)

/-- Both drift estimates use one constant depending on the dimension alone. -/
theorem l_drift (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ α : ℝ, 1 < α → ∀ lam η : ℝ, 0 < lam → 0 < η →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P lam η α a bs →
        ∀ m m' : ℕ, m ≤ m' → ∀ z : Fin d → ℤ,
          IsBigOGammaOne P
            (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))
              (fun x => PDE.vecEuclideanNorm (bs m ω x))) (Cb * (η * lam)) ∧
          IsBigOGammaOne P
            (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
              (fun x => PDE.vecEuclideanNorm (bs m' ω x - bs m ω x)))
            (Cb * (η * lam) * (3 : ℝ) ^ (-(α * m))) := by
  let D := 2 * (d : ℝ)
  have hd₀ : 0 < d := by omega
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hd₁]
  let K : ℝ := 2 * (1 - decayRatio)⁻¹
  have hK : 0 < K := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr decayRatio_lt_one))
  refine ⟨Real.exp 1 * D * K, by positivity, ?_⟩
  intro α hα lam η hlam hη Ω _ P _ a bs henv hscale m m' hmm' z
  have hA := mul_pos hη hlam
  have hβ : -α ≤ -(1 / 2) := by linarith only [hα]
  have hβ' : 1 / 2 - α ≤ -(1 / 2) := by linarith only [hα]
  constructor
  · have ht := Foundations.tail_of_lintegral_rpow_le
      (measurable_driftCubeNorm hd₀ (henv.2 m) z (m + 2)).aemeasurable (mul_pos hK hA) hD
      (fun p hp => show moment P p _ ≤ ENNReal.ofReal (p * (K * (η * lam))) from by
        have hp₁ := hD.trans hp
        have hcoef : 0 ≤ 2 * p * (η * lam) := by positivity
        simp_rw [← sum_increment_eq bs m]
        refine (moment_driftCubeNorm_sum_le P hd₀ z (m + 2) hp₁ _ (fun i _ =>
          measurable_increment henv.2 i)).trans ?_
        calc
          _ ≤ ∑ i ∈ Finset.range (m + 1), ENNReal.ofReal (2 * p * (η * lam) * decayRatio ^ i) := by
            refine Finset.sum_le_sum fun i hi => (moment_increment_le_of_le hd₀ henv hscale
              hA.le hp z (show i ≤ m + 2 from by have := Finset.mem_range.mp hi; omega)).trans ?_
            rw [← neg_mul, ← mul_assoc]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (decay_le_geometric hβ i) hcoef)
          _ ≤ _ := (sum_geometric_bound (m + 1) id (fun _ => le_rfl) hcoef).trans_eq
            (congrArg ENNReal.ofReal (by dsimp [K]; ring)))
    simpa only [driftCubeNorm, mul_assoc, IsBigOGammaOne] using ht
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    let T := (3 : ℝ) ^ (-(α * m))
    have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
    have ht := Foundations.tail_of_lintegral_rpow_le
      (measurable_driftCubeNorm hd₀ (f := fun ω x => bs (m + n) ω x - bs m ω x)
        ((henv.2 (m + n)).sub (henv.2 m)) z m).aemeasurable (mul_pos (mul_pos hK hA) hT) hD
      (fun p hp => show moment P p _ ≤ ENNReal.ofReal (p * (K * (η * lam) * T)) from by
        have hp₁ := hD.trans hp
        have hcoef : 0 ≤ 2 * p * (η * lam * T) := by positivity
        change moment P p (fun ω => driftCubeNorm z m (bs (m + n) ω - bs m ω)) ≤ _
        simp_rw [← sum_increment_add_eq bs m n]
        refine (moment_driftCubeNorm_sum_le P hd₀ z m hp₁ _ (fun j _ =>
          measurable_increment henv.2 (m + j + 1))).trans ?_
        calc
          _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (2 * p * (η * lam * T) * decayRatio ^ (j + 1)) := by
            refine Finset.sum_le_sum fun j _ => (moment_increment_le_of_add hd₀ henv hscale
              hA.le hp₁ z m (j + 1)).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (decay_le_geometric hβ' _) hcoef)
          _ ≤ _ := (sum_geometric_bound n (· + 1) (fun j => Nat.le_succ j) hcoef).trans_eq
            (congrArg ENNReal.ofReal (by dsimp [K]; ring)))
    simpa only [driftCubeNorm, T, mul_assoc, IsBigOGammaOne] using ht

end IsotropicDrift.DriftLimit
