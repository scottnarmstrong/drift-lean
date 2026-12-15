/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Gamma.Hoeffding
import IsotropicDrift.Foundations.Params.RemainingRows

/-! # Stage-zero class concentration and the union bound -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IsotropicDrift.StageZero

/-- The first bound in Section 10. Here the tile indices range
over one residue class and X is a centered matrix entry. -/
theorem class_average_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    {d : ℕ} {r c₀ s : ℝ} (hc : 0 < c₀) (hs : 0 ≤ s)
    (hcard : (3 : ℝ) ^ (-(d : ℝ)) * r ^ ((d : ℝ) / 2) ≤ Fintype.card ι)
    (hind : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 6 * Real.sqrt c₀)
    (hcenter : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    P {ω | s < |(∑ i, X i ω) / (Fintype.card ι : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-((3 : ℝ) ^ (-(d : ℝ)) *
        r ^ ((d : ℝ) / 2) * s ^ 2) / (72 * c₀))) := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hvar : (∑ _i : ι, (6 * Real.sqrt c₀) ^ 2) = n * (36 * c₀) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hc.le]
    norm_num [n]
  have hh := Foundations.measure_abs_finsetSum_ge_le_hoeffding (P := P)
    (s := Finset.univ) (X := X) (b := fun _ => 6 * Real.sqrt c₀)
    (hind.precomp Subtype.val_injective) (fun i _ => hm i)
    (fun i _ => (hb i).mono fun _ h => abs_le.mp h) (fun i _ => hcenter i)
    (by rw [hvar]; positivity) (u := s * n) (mul_nonneg hs hn.le)
  refine (measure_mono ?_).trans (hh.trans ?_)
  · intro ω hω
    have hω' : s < |(∑ i, X i ω) / n| := hω
    rw [abs_div, abs_of_pos hn, lt_div_iff₀ hn] at hω'
    exact hω'.le
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [hvar, show -(s * n) ^ 2 / (2 * (n * (36 * c₀))) = -(n * s ^ 2) / (72 * c₀) by
      field_simp [hn.ne', hc.ne']; ring]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_right hcard (sq_nonneg s))) (by positivity)

/-- The last union bound in Section 10 and Appendix A.
Each of the three scale families has at most (5 r₀)^d candidate centers. -/
theorem excess_union_bound {d : ℕ} (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (centers : Fin 3 → Type) [∀ j, Fintype (centers j)],
        (∀ j, (Fintype.card (centers j) : ℝ) ≤ (5 * S.r 0) ^ d) →
        ∀ bad : (Σ j, centers j) → (Fin d → Fin 3) → (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → Set Ω,
        (∀ q k i l, P (bad q k i l) ≤ ENNReal.ofReal
          (2 * Real.exp (-2 * ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ)))) →
        P (⋃ q, ⋃ k, ⋃ i, ⋃ l, bad q k i l) ≤
          ENNReal.ofReal ((1 / 2) * Real.exp (-(S.m 0 : ℝ) ^ 2)) := by
  classical
  obtain ⟨mbar, hbar⟩ := ScaleParameters.eventually_stagezero_exponential K hd (α := α)
  refine ⟨mbar, ?_⟩
  intro S hS Ω _ P centers _ hcard bad hbad
  let z := 2 * Real.exp (-2 * ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  let ι := (Σ j, centers j) × (Fin d → Fin 3) × (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d)
  let E (p : ι) := bad p.1 p.2.1 p.2.2.1 p.2.2.2
  have hUnion : (⋃ q, ⋃ k, ⋃ i, ⋃ l, bad q k i l) = ⋃ p, E p := by
    ext ω
    simp only [Set.mem_iUnion, E]
    exact ⟨fun ⟨q, k, i, l, h⟩ => ⟨⟨q, k, i, l⟩, h⟩,
      fun ⟨p, h⟩ => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, h⟩⟩
  have hcount : (Fintype.card (Σ j, centers j) : ℝ) ≤ 3 * (5 * S.r 0) ^ d := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin 3, (5 * S.r 0) ^ d := Finset.sum_le_sum fun j _ => hcard j
      _ = _ := by simp
  have htotal : (Fintype.card ι : ℝ) ≤
      (3 * (5 * S.r 0) ^ d) * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 := by
    have hEq : (Fintype.card ι : ℝ) =
        (Fintype.card (Σ j, centers j) : ℝ) * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 := by
      dsimp [ι]
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun,
        Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcount (show 0 ≤ (3 : ℝ) ^ d by positivity)) (sq_nonneg _)
  rw [hUnion]
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hbad p.1 p.2.1 p.2.2.1 p.2.2.2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right htotal hz).trans ?_
  convert hbar S hS 0 using 1
  dsimp [z]
  ring

end IsotropicDrift.StageZero
