/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-! # Arithmetic–geometric mean for the five dates in a contact witness -/

public section

open MeasureTheory

namespace IsotropicDrift.SeparatedProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem contact_pointwise (N : ℕ) (R : Fin 5 → ℕ) (S : Fin 5 → ℝ)
    (H p : ℝ) (hH : 1 ≤ H) (hp : 0 ≤ p) (hN : N ≤ ∑ i, R i)
    (hR : 1 ≤ R 0) (hS : ∀ i, 0 ≤ S i)
    (hpow : ∀ i, 1 ≤ R i → H ^ (5 * p * R i) ≤ S i) :
    H ^ (p * N) ≤ S 0 + (1 / 5) * ∑ i : Fin 4, S i.succ := by
  have hpos : 0 < H := zero_lt_one.trans_le hH
  let z : Fin 5 → ℝ := fun i => H ^ (5 * p * R i)
  have hz (i : Fin 5) : 0 ≤ z i := Real.rpow_nonneg hpos.le _
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin 5 => (1 / 5 : ℝ)) z (fun _ _ => by norm_num) (by norm_num) (fun i _ => hz i)
  have hprod : (∏ i : Fin 5, z i ^ (1 / 5 : ℝ)) = H ^ (p * ∑ i, (R i : ℝ)) := by
    simp only [z, ← Real.rpow_mul hpos.le,
      show ∀ x : ℝ, 5 * p * x * (1 / 5) = p * x from fun x => by ring]
    rw [Finset.mul_sum, Real.rpow_sum_of_pos hpos]
  have hv (i : Fin 5) : z i ≤ 1 + S i := by
    by_cases hi : 1 ≤ R i
    · exact (hpow i hi).trans (le_add_of_nonneg_left zero_le_one)
    · have he : R i = 0 := by omega
      simpa [z, he] using hS i
  have hzero : z 0 ≤ S 0 := hpow 0 hR
  have hone : 1 ≤ S 0 := (Real.one_le_rpow hH (by positivity)).trans (hpow 0 hR)
  calc
    _ ≤ H ^ (p * ∑ i, (R i : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hH
      apply mul_le_mul_of_nonneg_left _ hp
      exact_mod_cast hN
    _ ≤ ∑ i : Fin 5, (1 / 5 : ℝ) * z i := hprod ▸ hgm
    _ ≤ _ := by
      rw [Fin.sum_univ_succ, ← Finset.mul_sum]
      have hs : (∑ i : Fin 4, z i.succ) ≤ ∑ i : Fin 4, (1 + S i.succ) :=
        Finset.sum_le_sum fun i _ => hv i.succ
      rw [Finset.sum_add_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hs
      norm_num at hs
      linarith only [hs, hzero, hone]

/-- The inequalities in Section 14. The five dates start at j−9,
D denotes Υδ₁, and B is the event of contact. -/
theorem contact_amgm (B : Set Ω) (N : Ω → ℕ) (R : Fin 5 → Ω → ℕ)
    (S : Fin 5 → Ω → ℝ) (H p D : ℝ) (r : Fin 5 → ℝ)
    (hH : 1 ≤ H) (hp : 0 ≤ p) (hD : 0 ≤ D) (hr : ∀ i, 0 < r i)
    (hrmin : ∀ i, r 0 ≤ r i) (hlarge : 9 / 5 ≤ r 0 ^ (D / 4))
    (hN : ∀ ω ∈ B, N ω ≤ ∑ i, R i ω) (hR : ∀ ω ∈ B, 1 ≤ R 0 ω)
    (hS : ∀ i ω, 0 ≤ S i ω)
    (hpow : ∀ i ω, ω ∈ B → 1 ≤ R i ω → H ^ (5 * p * R i ω) ≤ S i ω)
    (hSi : ∀ i, Integrable (S i) P)
    (hE : ∀ i, (∫ ω, S i ω ∂P) ≤ 2 * r i ^ (-(3 * D) / 4)) :
    let Z := B.indicator (fun ω => H ^ (p * N ω))
    (∀ ω, Z ω ≤ S 0 ω + (1 / 5) * ∑ i : Fin 4, S i.succ ω) ∧
      (∫ ω, Z ω ∂P) ≤ (18 / 5) * r 0 ^ (-(3 * D) / 4) ∧
      (18 / 5) * r 0 ^ (-(3 * D) / 4) ≤ 2 * r 0 ^ (-D / 2) := by
  classical
  dsimp only
  have hpos : 0 ≤ H := zero_le_one.trans hH
  have hpoint (ω : Ω) :
      B.indicator (fun ω => H ^ (p * N ω)) ω ≤
        S 0 ω + (1 / 5) * ∑ i : Fin 4, S i.succ ω := by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      exact contact_pointwise _ _ _ _ _ hH hp (hN ω hω) (hR ω hω) (hS · ω)
        (fun i => hpow i ω hω)
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (hS 0 ω) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => hS i.succ ω))
  refine ⟨hpoint, ?_, ?_⟩
  · have hi : Integrable (fun ω => (1 / 5 : ℝ) * ∑ i : Fin 4, S i.succ ω) P :=
      (integrable_finsetSum _ fun i _ => hSi i.succ).const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg hpos _) ω)
      ((hSi 0).add hi) (Filter.Eventually.of_forall hpoint)).trans ?_
    change (∫ ω, S 0 ω + (1 / 5 : ℝ) * ∑ i : Fin 4, S i.succ ω ∂P) ≤ _
    rw [integral_add (hSi 0) hi, integral_const_mul, integral_finsetSum _ (fun i _ => hSi i.succ)]
    have hb (i : Fin 5) : (∫ ω, S i ω ∂P) ≤ 2 * r 0 ^ (-(3 * D) / 4) :=
      (hE i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hr 0) (hrmin i) (by linarith only [hD])) (by norm_num))
    have hs : (∑ i : Fin 4, ∫ ω, S i.succ ω ∂P) ≤
        ∑ _ : Fin 4, 2 * r 0 ^ (-(3 * D) / 4) := Finset.sum_le_sum fun i _ => hb i.succ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    norm_num at hs
    linarith only [hs, hb 0]
  · calc
      _ ≤ (2 * r 0 ^ (D / 4)) * r 0 ^ (-(3 * D) / 4) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (Real.rpow_nonneg (hr 0).le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add (hr 0)]
        congr 2
        ring

end IsotropicDrift.SeparatedProb
end
