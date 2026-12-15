/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.LatticeCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Transfer along two lattice walks -/

public section

open Finset

namespace IsotropicDrift.Foundations.MomentComb

variable {d : ℕ}

private theorem frequency_le (hd : 1 ≤ d) (a u : Fin d → ℤ) (L : ℕ) (hL : 1 ≤ L)
    (T : Finset (Fin d → ℤ)) (hT : (L : ℝ) ^ d / 2 ≤ T.card)
    (hrange : ∀ y ∈ T, ∀ k, |y k - a k| ≤ (3 * L : ℕ))
    (P : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hP : ∀ y ∈ T, u ∈ P y → SegMeetsCell a y u) :
    ((T.filter fun y => u ∈ P y).card : ℝ) / T.card ≤
      (2 * (18 : ℝ) ^ d) * (1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ)) := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : (0 : ℝ) < T.card := (by positivity : 0 < (L : ℝ) ^ d / 2) |>.trans_le hT
  have hsub : T.filter (fun y => u ∈ P y) ⊆ T.filter (fun y => SegMeetsCell a y u) := by
    intro y hy
    obtain ⟨hy, hu⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hP y hy hu⟩
  have hcount := (Nat.cast_le.mpr (card_le_card hsub) : (_ : ℝ) ≤ _).trans
    (card_filter_segMeetsCell_le hd a u (L := 3 * L) (by omega) T hrange)
  push_cast at hcount
  rw [mul_pow, ← mul_assoc, ← mul_pow, show (6 : ℝ) * 3 = 18 by norm_num] at hcount
  let x : ℝ := 1 + (latticeDist a u : ℝ)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hrepr : x ^ (1 - (d : ℝ)) = (x ^ (d - 1))⁻¹ := by
    rw [show 1 - (d : ℝ) = -((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
      Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [hrepr]
  apply (div_le_iff₀ hcard).2
  have hT' : (L : ℝ) ^ d ≤ 2 * T.card := by linarith only [hT]
  calc
    _ ≤ (18 : ℝ) ^ d * (L : ℝ) ^ d / x ^ (d - 1) := hcount
    _ ≤ (18 : ℝ) ^ d * (2 * T.card) / x ^ (d - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem holder_exponents (hd : 1 ≤ d) :
    Real.HolderConjugate (2 * (d : ℝ) / (2 * d - 1)) (2 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 2 * (d : ℝ) := by linarith
  have hq : 0 < 2 * (d : ℝ) - 1 := by linarith
  apply Real.holderConjugate_iff.mpr
  constructor
  · apply (lt_div_iff₀ hq).2
    linarith
  · field_simp
    ring

private theorem average_one_leg_le (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C)
    (hshell : ∀ (a : Fin d → ℤ) (M : ℕ),
      (∑ u ∈ latticeBall a M,
        ((1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))) ^ (2 * (d : ℝ) / (2 * d - 1))) ^
      ((2 * (d : ℝ) - 1) / (2 * d)) ≤ C * ((M : ℝ) + 1) ^ (1 / 2 : ℝ))
    (a : Fin d → ℤ) (L : ℕ) (hL : 1 ≤ L)
    (T S : Finset (Fin d → ℤ)) (hT : (L : ℝ) ^ d / 2 ≤ T.card)
    (hrange : ∀ y ∈ T, ∀ k, |y k - a k| ≤ (3 * L : ℕ))
    (P : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hP : ∀ y ∈ T, P y ⊆ S)
    (hseg : ∀ y ∈ T, ∀ u ∈ P y, SegMeetsCell a y u)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ u ∈ S, 0 ≤ f u) (G : ℝ)
    (hnorm : (∑ u ∈ S, f u ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
      2 * (L : ℝ) ^ (1 / 2 : ℝ) * G) :
    (∑ y ∈ T, ∑ u ∈ P y, f u) / T.card ≤
      (8 * (18 : ℝ) ^ d * C) * L * G := by
  classical
  let ω : (Fin d → ℤ) → ℝ := fun u => (1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))
  let K : ℝ := 2 * (18 : ℝ) ^ d
  let W := S ∩ latticeBall a (3 * L)
  let p' : ℝ := 2 * (d : ℝ) / (2 * d - 1)
  let p : ℝ := 2 * (d : ℝ)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hL'
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < p := by dsimp only [p]; linarith
  have hp' : 0 < p' := div_pos hp (by linarith)
  have hp'inv : 1 / p' = (2 * (d : ℝ) - 1) / (2 * d) := by
    rw [one_div, show p' = _ from rfl, inv_div]
  have hω (u : Fin d → ℤ) : 0 ≤ ω u := Real.rpow_nonneg (by positivity) _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfW : ∀ u ∈ W, 0 ≤ f u := fun u hu => hf u (mem_inter.mp hu).1
  have hPW (y : Fin d → ℤ) (hy : y ∈ T) : P y ⊆ W := by
    intro u hu
    exact mem_inter.mpr ⟨hP y hy hu,
      mem_latticeBall_iff.mpr (latticeDist_le_of_segMeetsCell hd (hrange y hy) (hseg y hy u hu))⟩
  have hswap : (∑ y ∈ T, ∑ u ∈ P y, f u) / T.card =
      ∑ u ∈ W, (((T.filter fun y => u ∈ P y).card : ℝ) / T.card) * f u := by
    have he (y : Fin d → ℤ) (hy : y ∈ T) : W.filter (fun u => u ∈ P y) = P y := by
      ext u
      exact mem_filter.trans ⟨And.right, fun hu => ⟨hPW y hy hu, hu⟩⟩
    have hs : (∑ y ∈ T, ∑ u ∈ P y, f u) =
        ∑ y ∈ T, ∑ u ∈ W, if u ∈ P y then f u else 0 := by
      apply sum_congr rfl
      intro y hy
      rw [← sum_filter, he y hy]
    rw [hs, sum_comm, sum_div]
    apply sum_congr rfl
    intro u hu
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hshell' : (∑ u ∈ W, ω u ^ p') ^ (1 / p') ≤
      C * (2 * (L : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hp'inv]
    have hs := hshell a (3 * L)
    refine (Real.rpow_le_rpow (sum_nonneg fun u _ => Real.rpow_nonneg (hω u) _)
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun u _ _ => Real.rpow_nonneg (hω u) _)
      (div_nonneg (by linarith only [hd']) hp.le)).trans (hs.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hrad : ((3 * L : ℕ) : ℝ) + 1 ≤ 4 * (L : ℝ) := by push_cast; linarith
    refine (Real.rpow_le_rpow (by positivity) hrad (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hL0.le]
    norm_num [← Real.sqrt_eq_rpow]
  have hnorm' : (∑ u ∈ W, f u ^ p) ^ (1 / p) ≤ 2 * (L : ℝ) ^ (1 / 2 : ℝ) * G :=
    (Real.rpow_le_rpow (sum_nonneg fun u hu => Real.rpow_nonneg (hfW u hu) _)
      (sum_le_sum_of_subset_of_nonneg inter_subset_left fun u hu _ => Real.rpow_nonneg (hf u hu) _)
      (by positivity)).trans hnorm
  rw [hswap]
  calc
    _ ≤ ∑ u ∈ W, K * ω u * f u :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
        (frequency_le hd a u L hL T hT hrange P fun y hy => hseg y hy u) (hfW u hu)
    _ = K * ∑ u ∈ W, ω u * f u := by rw [mul_sum]; simp only [mul_assoc]
    _ ≤ K * ((∑ u ∈ W, ω u ^ p') ^ (1 / p') * (∑ u ∈ W, f u ^ p) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left
        (Real.inner_le_Lp_mul_Lq_of_nonneg W (holder_exponents hd) (fun u _ => hω u) hfW) hK
    _ ≤ K * ((C * (2 * (L : ℝ) ^ (1 / 2 : ℝ))) * (2 * (L : ℝ) ^ (1 / 2 : ℝ) * G)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hshell' hnorm' (Real.rpow_nonneg (sum_nonneg fun u hu =>
          Real.rpow_nonneg (hfW u hu) _) _) (by positivity)) hK
    _ = _ := by
      have hh : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = L := by
        rw [← Real.rpow_add hL0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      dsimp only [K]
      linear_combination (8 * (18 : ℝ) ^ d * C * G) * hh

/-- Transfer of drift cost along the minimizing pair of legs (Section 14,
e.mom.transfer). In units of the child mesh `r`, `L = R_U/r` is the parent side.
`T` contains the targets (at least `L^d/2`); their sup-distance to either start is
at most `3L` by the coordinate box of Step 5. `P` contains the cells on each leg,
which are distinct within a leg by coordinate monotonicity and meet the center
segment by the walk rule. The two legs are summed separately, including any shared cells.
`f j u` is the normalized norm on `4u` and `G j` the normalized norm on `4U`.
`hnorm` is the finite norm bound from the overlap of the enlarged child cells. -/
theorem comparison_transfer (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (r : ℝ) (T S : Finset (Fin d → ℤ))
      (a : Fin 2 → Fin d → ℤ) (P : Fin 2 → (Fin d → ℤ) → Finset (Fin d → ℤ))
      (J : Finset ℕ) (f : ℕ → (Fin d → ℤ) → ℝ) (G : ℕ → ℝ) (y₀ : Fin d → ℤ),
      1 ≤ L → 0 < r → (L : ℝ) ^ d / 2 ≤ T.card →
      (∀ i y, y ∈ T → ∀ k, |y k - a i k| ≤ (3 * L : ℕ)) →
      (∀ i y, y ∈ T → P i y ⊆ S) →
      (∀ i y, y ∈ T → ∀ u ∈ P i y, SegMeetsCell (a i) y u) →
      (∀ j ∈ J, ∀ u ∈ S, 0 ≤ f j u) → (∀ j ∈ J, 0 ≤ G j) →
      (∀ j ∈ J, (∑ u ∈ S, f j u ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
        2 * (L : ℝ) ^ (1 / 2 : ℝ) * G j) →
      (∀ y ∈ T, (∑ i, ∑ u ∈ P i y₀, ∑ j ∈ J, r * f j u) ≤
        ∑ i, ∑ u ∈ P i y, ∑ j ∈ J, r * f j u) →
      (∑ i, ∑ u ∈ P i y₀, ∑ j ∈ J, r * f j u) ≤ C * ∑ j ∈ J, (r * L) * G j := by
  classical
  obtain ⟨K, hK, hshell⟩ := exists_lp_omega_le hd
  let A : ℝ := 8 * (18 : ℝ) ^ d * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max 1 (2 * A), le_max_left _ _, ?_⟩
  intro L r T S a P J f G y₀ hL hr hT hdist hP hseg hf hG hnorm hmin
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hL'
  have hcard : (0 : ℝ) < T.card := (by positivity : 0 < (L : ℝ) ^ d / 2) |>.trans_le hT
  let cost (y : Fin d → ℤ) : ℝ := ∑ i, ∑ u ∈ P i y, ∑ j ∈ J, r * f j u
  have hav : cost y₀ ≤ (∑ y ∈ T, cost y) / T.card := by
    apply (le_div_iff₀ hcard).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hmin
  have hswap : (∑ y ∈ T, cost y) / T.card =
      ∑ j ∈ J, ∑ i : Fin 2, r * ((∑ y ∈ T, ∑ u ∈ P i y, f j u) / T.card) := by
    dsimp only [cost]
    have he (y : Fin d → ℤ) : (∑ i, ∑ u ∈ P i y, ∑ j ∈ J, r * f j u) =
        ∑ j ∈ J, ∑ i : Fin 2, ∑ u ∈ P i y, r * f j u := by
      simp_rw [sum_comm (s := P _ y) (t := J)]
      rw [sum_comm]
    simp_rw [he]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro i hi
    simp_rw [← mul_sum]
    exact mul_div_assoc _ _ _
  change cost y₀ ≤ _
  refine hav.trans (hswap.le.trans ?_)
  calc
    _ ≤ ∑ j ∈ J, ∑ _i : Fin 2, r * (A * L * G j) := by
      apply sum_le_sum
      intro j hj
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (average_one_leg_le hd K hK hshell (a i) L hL T S hT (fun y hy => hdist i y hy)
          (P i) (hP i) (hseg i) (f j) (hf j hj) (G j) (hnorm j hj)) hr.le
    _ = (2 * A) * ∑ j ∈ J, (r * L) * G j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun j hj => mul_nonneg (mul_nonneg hr.le hL0.le) (hG j hj))

end IsotropicDrift.Foundations.MomentComb

end
