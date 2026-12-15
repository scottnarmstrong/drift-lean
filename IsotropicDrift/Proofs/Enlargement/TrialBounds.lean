/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Foundations.GeomCount.JBound
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Analysis.Complex.Exponential

/-!
# Dilation budget and separation of trigger directions
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem sum_muStage_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (∑ k ∈ Finset.range n, muStage d k) ≤ 2 / ((6 : ℝ) ^ 10) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, muStage d k) ≤
      (2 - 2 * (1 / 2 : ℝ) ^ n) / (6 : ℝ) ^ 10 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hμ : muStage d n ≤ (1 / 2 : ℝ) ^ n / (6 : ℝ) ^ 10 := by
        unfold muStage
        rw [pow_add, mul_inv, div_eq_mul_inv, ← inv_pow]
        have hbase : (6 : ℝ) ≤ 2 * (d : ℝ) := by linarith only [hd']
        have hbase' : (2 : ℝ) ≤ 2 * (d : ℝ) := (by norm_num : (2 : ℝ) ≤ 6).trans hbase
        have hi : (2 * (d : ℝ))⁻¹ ≤ 1 / 2 := by
          simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hbase'
        have h10 : ((2 * (d : ℝ)) ^ 10)⁻¹ ≤ ((6 : ℝ) ^ 10)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hbase _)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi _) h10
          (by positivity) (by positivity)
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, hμ]
  apply (hsum n).trans
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

theorem phase_dilation_product_lt {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + muStage d k)) ^ 7 < 1.0001 := by
  have hsum := sum_muStage_le hd n
  have hprod := Real.prod_one_add_le_exp_sum (Finset.range n)
    (f := muStage d) (fun k => by
      unfold muStage
      positivity)
  have hP : 0 ≤ ∏ k ∈ Finset.range n, (1 + muStage d k) := by
    apply Finset.prod_nonneg
    intro k _
    unfold muStage
    positivity
  refine (pow_le_pow_left₀ hP hprod 7).trans_lt ?_
  rw [← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  refine (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans_lt ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num)

private theorem near_trigger_dot_le {q : Vec d × ℝ} {C : LBall d}
    {z : Vec d} (hzC : z ∈ frontier C.ball)
    (hdepth : C.radius - vecEuclideanNorm (q.1 - C.center) < -(varthetaD d * q.2)) :
    vecDot (z - q.1) (unitNormal C.center q.1) < -(varthetaD d * q.2) := by
  have hz := norm_eq_radius_of_frontier hzC
  have hl := zero_le_norm_add_sub_sub_vecDot C.center q.1 (z - q.1)
  rw [show q.1 + (z - q.1) = z by abel, hz] at hl
  change 0 ≤ C.radius - vecEuclideanNorm (q.1 - C.center) -
    vecDot (z - q.1) (unitNormal C.center q.1) at hl
  linarith only [hdepth, hl]

theorem trigger_normals_separate {U : Set (LBall d)} {q : Vec d × ℝ} {C : LBall d}
    {a : Vec d} {H : ℝ} (ha : q.1 ≠ a) (hH : 0 ≤ H) (hold : eBall a H ⊆ ballsUnion U)
    (hc : C ∈ nearBalls U q)
    (hdepth : C.radius - vecEuclideanNorm (q.1 - C.center) < -(varthetaD d * q.2))
    (hcurv : (10 * Real.sqrt d * q.2) ^ 2 / (2 * vecEuclideanNorm (q.1 - a)) ≤
      H - vecEuclideanNorm (q.1 - a)) :
    varthetaD d * q.2 ≤
      (10 * Real.sqrt d * q.2) *
        vecEuclideanNorm (unitNormal a q.1 - unitNormal C.center q.1) := by
  obtain ⟨z, ⟨hzC, hzU⟩, hzq⟩ := hc.1.2
  have hzout : z ∉ ballsUnion U := by
    have hU : IsOpen (ballsUnion U) :=
      isOpen_iUnion fun B => isOpen_iUnion fun _ => enlargement_isOpen_eBall B.center B.radius
    rw [hU.frontier_eq] at hzU
    exact hzU.2
  have hzH : H ≤ vecEuclideanNorm (z - a) := le_of_not_gt fun h => hzout (hold h)
  have hcurv' := (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (le_of_lt hzq) 2)
    (mul_nonneg two_pos.le (vecEuclideanNorm_nonneg _))).trans hcurv
  have hu := sub_sq_div_le_vecDot_radialDir ha hH
    (by rwa [show q.1 + (z - q.1) = z by abel])
  have hu' : 0 ≤ vecDot (z - q.1) (unitNormal a q.1) := by
    change _ ≤ vecDot (z - q.1) (radialDir a q.1)
    linarith only [hu, hcurv']
  have hv' := near_trigger_dot_le hzC hdepth
  have hac := le_abs_self (vecDot (z - q.1) (unitNormal a q.1 - unitNormal C.center q.1))
  have hcs := abs_vecDot_le_vecEuclideanNorm_mul (z - q.1)
    (unitNormal a q.1 - unitNormal C.center q.1)
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hzq)
    (vecEuclideanNorm_nonneg (unitNormal a q.1 - unitNormal C.center q.1))
  rw [vecDot_eq_dotProduct, dotProduct_sub, ← vecDot_eq_dotProduct,
    ← vecDot_eq_dotProduct] at hac hcs
  linarith only [hu', hv', hac, hcs, hmul]

theorem card_moves_le_jAttach_of_separated {d : ℕ} (hd : 3 ≤ d)
    {e : ℝ} (he₁ : e ≤ 1) (he : 1 / (33 * ((d : ℝ) + 1) * Real.sqrt d) ≤ e)
    {ι : Type*} [Fintype ι] (v : ι → Vec d) (hv : ∀ i, vecEuclideanNorm (v i) = 1)
    (hsep : Pairwise fun i j => e < vecEuclideanNorm (v i - v j)) :
    Fintype.card ι ≤ jAttach d := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from by omega)
  have hpos : 0 < e := lt_of_lt_of_le (by positivity : 0 < 1 / (33 * ((d : ℝ) + 1) * Real.sqrt d)) he
  have h := card_separated_on_sphere_le (by omega : 1 ≤ d) hpos he₁ v hv hsep
  unfold jAttach
  exact Nat.cast_le.mp ((h.trans (J_bound hd he)).trans (Nat.le_ceil _))


end IsotropicDrift.Construction

end
