/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Graph nodes `d.contr-test` and `e.contr.test`

Section 10: with `r = r_n`, `L = L_n`, `T = r_{n+1} = L r` and
`H = r 3^{⌊3(m_{n+1}-m_n)/4⌋}` (`Construction.contrSide`), one has `H ≥ L^{3/4} r / 3` and
`T / H ≥ L^{1/4}`; the cube `Q = y + T□₀` of the test is tiled up to a null set by the `(T/H)^d`
pairwise disjoint cubes `V` of side `H` of `Construction.contrTiles`, so that the average
`(H/T)^d ∑_V Ã(V)` in `e.contr.test` is a mean over the tiling.  The stopped cubes are
`Construction.IsStopped` and the event is `Construction.contrTest`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem graphNodeB_m_le_succ (p : ConstructionParams d) (n : ℕ) :
    p.S.m n ≤ p.S.m (n + 1) := by
  change p.S.mShifted (n + 2) ≤ p.S.mShifted (n + 2 + 1)
  have ht := p.K.tau_pos p.S.one_lt_alpha
  nth_rewrite 2 [ScaleParameters.mShifted]
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (p.S.mShifted (n + 2)))
    (by linarith only [ht] : 1 ≤ 1 + p.K.tau p.α / 2)).trans (Nat.le_ceil _)

/-- `L_n = 3^{m_{n+1} - m_n}`. -/
theorem graphNodeB_bigL_eq_pow (p : ConstructionParams d) (n : ℕ) :
    p.S.bigL n = (3 : ℝ) ^ (p.S.m (n + 1) - p.S.m n) := by
  unfold ScaleParameters.bigL ScaleParameters.r
  rw [pow_sub₀ _ (by norm_num : (3 : ℝ) ≠ 0) (graphNodeB_m_le_succ p n), div_eq_mul_inv]

private theorem graphNodeB_rpow_bigL (p : ConstructionParams d) (n : ℕ) (a : ℝ) :
    p.S.bigL n ^ a = (3 : ℝ) ^ (((p.S.m (n + 1) - p.S.m n : ℕ) : ℝ) * a) := by
  rw [graphNodeB_bigL_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- **`d.contr-test`, the tile side** (Section 10): `H ≥ L^{3/4} r / 3`. -/
theorem graphNodeB_le_contrSide (p : ConstructionParams d) (n : ℕ) :
    p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n / 3 ≤ contrSide p n := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hk : (p.S.m (n + 1) - p.S.m n : ℕ) * 3 ≤ 4 * contrExp p n + 4 := by
    unfold contrExp
    omega
  have hk' : ((p.S.m (n + 1) - p.S.m n : ℕ) : ℝ) * (3 / 4) ≤ (contrExp p n : ℝ) + 1 := by
    have h : (((p.S.m (n + 1) - p.S.m n : ℕ) * 3 : ℕ) : ℝ) ≤
        ((4 * contrExp p n + 4 : ℕ) : ℝ) := Nat.cast_le.mpr hk
    push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
    linarith only [h]
  have hpow : p.S.bigL n ^ (3 / 4 : ℝ) ≤ 3 * (3 : ℝ) ^ contrExp p n := by
    rw [graphNodeB_rpow_bigL]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk').trans_eq ?_
    rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast, mul_comm]
  unfold contrSide
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  calc p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n
      ≤ 3 * (3 : ℝ) ^ contrExp p n * p.S.r n := mul_le_mul_of_nonneg_right hpow hr.le
    _ = p.S.r n * (3 : ℝ) ^ contrExp p n * 3 := by ring

/-- **`d.contr-test`, the ratio** (Section 10): `T / H ≥ L^{1/4}`. -/
theorem graphNodeB_bigL_le_ratio (p : ConstructionParams d) (n : ℕ) :
    p.S.bigL n ^ (1 / 4 : ℝ) ≤ p.S.r (n + 1) / contrSide p n := by
  obtain ⟨hside, -⟩ := contrSide_mul_odd p n
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hq : p.S.r (n + 1) / contrSide p n =
      (3 : ℝ) ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) := by
    rw [div_eq_iff hH.ne']
    exact hside.symm
  have hk : (p.S.m (n + 1) - p.S.m n : ℕ) ≤
      4 * (p.S.m (n + 1) - p.S.m n - contrExp p n) := by
    unfold contrExp
    omega
  have hk' : ((p.S.m (n + 1) - p.S.m n : ℕ) : ℝ) * (1 / 4) ≤
      ((p.S.m (n + 1) - p.S.m n - contrExp p n : ℕ) : ℝ) := by
    have h : ((p.S.m (n + 1) - p.S.m n : ℕ) : ℝ) ≤
        ((4 * (p.S.m (n + 1) - p.S.m n - contrExp p n) : ℕ) : ℝ) := Nat.cast_le.mpr hk
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    linarith only [h]
  rw [hq, graphNodeB_rpow_bigL, ← Real.rpow_natCast (3 : ℝ)
    (p.S.m (n + 1) - p.S.m n - contrExp p n)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk'

/-- **`d.contr-test`** (Section 10): `T = L r`, `H ≥ L^{3/4} r / 3` and
`T / H ≥ L^{1/4}`. -/
theorem graphNodeB_d_contr_test (p : ConstructionParams d) (n : ℕ) :
    p.S.r (n + 1) = p.S.bigL n * p.S.r n ∧
      p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n / 3 ≤ contrSide p n ∧
      p.S.bigL n ^ (1 / 4 : ℝ) ≤ p.S.r (n + 1) / contrSide p n := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  refine ⟨?_, graphNodeB_le_contrSide p n, graphNodeB_bigL_le_ratio p n⟩
  unfold ScaleParameters.bigL
  rw [div_mul_cancel₀ _ hr.ne']

/-- **`e.contr.test`, the tiling** (Section 10): the cube `Q = y + T□₀` contains
the cubes `V = y + Hj + H□₀`, `j ∈ contrTiles`; these are pairwise disjoint, exhaust the volume
of `Q`, and there are `(T/H)^d` of them. -/
theorem graphNodeB_e_contr_test_tiling (p : ConstructionParams d) (n : ℕ) (y : Vec d) :
    let V := fun j : Fin d → ℤ => cube (y + contrSide p n • latticePoint j) (contrSide p n)
    (∀ j ∈ contrTiles p n, V j ⊆ cube y (p.S.r (n + 1))) ∧
      (contrTiles p n : Set (Fin d → ℤ)).PairwiseDisjoint V ∧
      volume (cube y (p.S.r (n + 1)) \ ⋃ j ∈ contrTiles p n, V j) = 0 ∧
      ((contrTiles p n).card : ℝ) = (p.S.r (n + 1) / contrSide p n) ^ d := by
  intro V
  obtain ⟨h1, h2, h3⟩ := contrTiles_partition p n y
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨hside, q, hq⟩ := contrSide_mul_odd p n
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hK : p.S.r (n + 1) / contrSide p n =
      ((3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) : ℕ) : ℝ) := by
    rw [div_eq_iff hH.ne', Nat.cast_pow, Nat.cast_ofNat]
    exact hside.symm
  have hcard : (contrTiles p n).card =
      (3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n)) ^ d := by
    unfold contrTiles
    rw [Fintype.card_piFinset]
    simp only [hq, show (2 * q + 1 - 1) / 2 = q by omega, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hcard, hK, Nat.cast_pow]

end IsotropicDrift.GraphNodesB

end
