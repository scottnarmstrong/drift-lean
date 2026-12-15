/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Gram

/-! # The normalized sum of nearly orthogonal unit normals

For unit vectors `v i` with `|v i ⬝ v j| ≤ ε` the normalized sum `u` has a positive dot product
with every member, of size about `n ^ (-1 / 2)`
(Section 7, proof of Proposition p.fixed, "attached union" step and (e):
`ν_j ⬝ u ≥ 0.99 / √d`; Section 8, proof of the clearing proposition:
`ν_* ⬝ n_i ≥ 0.8 / √d`, and the extension proposition: `0.9 / √d`).
-/

public section

open PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The sum of the family divided by its Euclidean norm (zero if the sum vanishes). -/
@[expose] noncomputable def normalizedSum (v : ι → Vec d) : Vec d :=
  (vecEuclideanNorm (∑ i, v i))⁻¹ • ∑ i, v i

/-- Each member of a nearly orthogonal unit family has dot product at least `1 - (n - 1) ε`
with the sum. -/
theorem one_sub_le_vecDot_sum (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ}
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) (j : ι) :
    1 - ((Fintype.card ι : ℝ) - 1) * ε ≤ vecDot (v j) (∑ i, v i) := by
  classical
  have hsum : vecDot (v j) (∑ i, v i) =
      (∑ i ∈ Finset.univ.erase j, vecDot (v j) (v i)) + 1 := by
    rw [← vecDot_self_of_unit (hunit j), vecDot_eq_dotProduct, dotProduct_sum]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have hlow : ∑ _i ∈ Finset.univ.erase j, (-ε) ≤
      ∑ i ∈ Finset.univ.erase j, vecDot (v j) (v i) :=
    Finset.sum_le_sum fun i hi =>
      (abs_le.mp (hpair (Finset.ne_of_mem_erase hi).symm)).1
  have hcard : (((Finset.univ : Finset ι).erase j).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlow
  linarith only [hsum, hlow]

/-- The squared norm of the sum of a nearly orthogonal unit family is at most
`n (1 + (n - 1) ε)`. -/
theorem vecEuclideanNorm_sum_sq_le (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) :
    vecEuclideanNorm (∑ i, v i) ^ 2 ≤
      (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * ε) := by
  have h := vecEuclideanNorm_sq_sum_smul_le v hunit hε hpair (fun _ => 1)
  simpa only [one_smul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_comm (1 + ((Fintype.card ι : ℝ) - 1) * ε)] using h

/-- For a nonempty nearly orthogonal unit family with `(n - 1) ε < 1`, the sum is nonzero and
the normalized sum is a unit vector `u` with
`v j ⬝ u ≥ (1 - (n - 1) ε) / √(n (1 + (n - 1) ε))` for every `j`. -/
theorem normalizedSum_spec [Nonempty ι] (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1) :
    vecEuclideanNorm (normalizedSum v) = 1 ∧
      ∀ j, (1 - ((Fintype.card ι : ℝ) - 1) * ε) /
          Real.sqrt ((Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * ε)) ≤
        vecDot (v j) (normalizedSum v) := by
  have hnum : 0 < 1 - ((Fintype.card ι : ℝ) - 1) * ε := sub_pos.mpr hsize
  have hpos : 0 < vecEuclideanNorm (∑ i, v i) := by
    refine lt_of_le_of_ne (vecEuclideanNorm_nonneg _) fun h => ?_
    obtain ⟨j⟩ := ‹Nonempty ι›
    have h' := one_sub_le_vecDot_sum v hunit hpair j
    rw [vecEuclideanNorm_eq_zero_iff.mp h.symm, vecDot_eq_dotProduct, dotProduct_zero] at h'
    exact (hnum.trans_le h').false
  refine ⟨?_, fun j => ?_⟩
  · rw [normalizedSum, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  have hle : vecEuclideanNorm (∑ i, v i) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * ε)) :=
    Real.le_sqrt_of_sq_le (vecEuclideanNorm_sum_sq_le v hunit hε hpair)
  have hdot : vecDot (v j) (normalizedSum v) =
      vecDot (v j) (∑ i, v i) / vecEuclideanNorm (∑ i, v i) := by
    rw [normalizedSum, vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
      vecDot_eq_dotProduct]
  rw [hdot]
  exact div_le_div₀ (hnum.le.trans (one_sub_le_vecDot_sum v hunit hpair j))
    (one_sub_le_vecDot_sum v hunit hpair j) hpos hle

/-- Dimensional form of `normalizedSum_spec`: if `d ε ≤ θ < 1` and the family is nonempty,
then it has at most `d` members, `u` is a unit vector and `v j ⬝ u ≥ (1 - θ) / √(d (1 + θ))`. -/
theorem le_vecDot_normalizedSum_of_dim [Nonempty ι] (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε θ : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hθ : (d : ℝ) * ε ≤ θ) (hθ1 : θ < 1) :
    Fintype.card ι ≤ d ∧ vecEuclideanNorm (normalizedSum v) = 1 ∧
      ∀ j, (1 - θ) / Real.sqrt (d * (1 + θ)) ≤ vecDot (v j) (normalizedSum v) := by
  have hcard : Fintype.card ι ≤ d :=
    card_le_of_abs_dot_small_dimensional v hunit hε hpair (hθ.trans_lt hθ1)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnd : (Fintype.card ι : ℝ) ≤ d := by exact_mod_cast hcard
  have hκ : ((Fintype.card ι : ℝ) - 1) * ε ≤ θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hnd]) hε).trans hθ
  have hκ0 : 0 ≤ ((Fintype.card ι : ℝ) - 1) * ε :=
    mul_nonneg (sub_nonneg.mpr hn1) hε
  obtain ⟨hu, hdot⟩ := normalizedSum_spec v hunit hε hpair (hκ.trans_lt hθ1)
  refine ⟨hcard, hu, fun j => le_trans ?_ (hdot j)⟩
  refine div_le_div₀ (sub_nonneg.mpr (hκ.trans hθ1.le)) (sub_le_sub_left hκ 1)
    (Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans_le hn1) (by linarith only [hκ0]))) ?_
  exact Real.sqrt_le_sqrt (mul_le_mul hnd (by linarith only [hκ]) (by linarith only [hκ0])
    (Nat.cast_nonneg d))

/-- Numerical comparison used to evaluate `le_vecDot_normalizedSum_of_dim`. -/
private theorem div_sqrt_le_of_sq_le {d : ℕ} {c θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : c ^ 2 * (1 + θ) ≤ (1 - θ) ^ 2) :
    c / Real.sqrt d ≤ (1 - θ) / Real.sqrt (d * (1 + θ)) := by
  have h1 : (0 : ℝ) < 1 + θ := by linarith only [hθ]
  have hs : c * Real.sqrt (1 + θ) ≤ 1 - θ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hθ1) ?_
    rwa [mul_pow, Real.sq_sqrt h1.le]
  have hpos : 0 < Real.sqrt (1 + θ) := Real.sqrt_pos.mpr h1
  rw [Real.sqrt_mul (Nat.cast_nonneg d), mul_comm (Real.sqrt d),
    ← div_div (1 - θ)]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hpos).mpr hs) (Real.sqrt_nonneg _)

/-- If `d ε ≤ 1 / 200`, the normalized sum `u` of a nonempty nearly orthogonal unit family has
`v j ⬝ u ≥ 0.99 / √d` (Section 7, "attached union" step and (e)). -/
theorem le_vecDot_normalizedSum_ninetyNine [Nonempty ι] (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : (d : ℝ) * ε ≤ 1 / 200) (j : ι) :
    (99 / 100) / Real.sqrt d ≤ vecDot (v j) (normalizedSum v) :=
  (div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num)).trans
    ((le_vecDot_normalizedSum_of_dim v hunit hε hpair hsmall (by norm_num)).2.2 j)

/-- If `d ε ≤ 1 / 10` (for instance `ε = 1 / (10 d)`), the normalized sum `u` of a nonempty
nearly orthogonal unit family has `v j ⬝ u ≥ 0.85 / √d` (Section 8 uses `0.8 / √d`
after transporting the normals). -/
theorem le_vecDot_normalizedSum_eightyFive [Nonempty ι] (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : (d : ℝ) * ε ≤ 1 / 10) (j : ι) :
    (85 / 100) / Real.sqrt d ≤ vecDot (v j) (normalizedSum v) :=
  (div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num)).trans
    ((le_vecDot_normalizedSum_of_dim v hunit hε hpair hsmall (by norm_num)).2.2 j)

/-- The threshold `(2 (d + 1))^{-1/2}` lies below `0.99 / √d` (Section 7, "attached union"
step: `ν_j ⬝ u ≥ 0.99 / √d ≥ 1 / √(2 (d + 1))`). -/
theorem inv_sqrt_two_mul_add_one_le (hd : 0 < d) :
    (Real.sqrt (2 * (d + 1)))⁻¹ ≤ (99 / 100) / Real.sqrt d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : Real.sqrt d ≤ (99 / 100) * Real.sqrt (2 * (d + 1)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hd'.le, Real.sq_sqrt (by positivity)]
    linarith only [hd']
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr hd'), one_mul]
  exact h

end IsotropicDrift.Foundations
