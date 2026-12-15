/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Lattice terms equal to one in the update denominator

The paper, Section 11.
-/

public section

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations

variable {d : ℕ}

private theorem inner_factor_ge_quarter (hd : 3 ≤ d) :
    (1 / 4 : ℝ) ≤ 0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) := by
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hpow : (3 : ℝ) ^ (⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ) ≤ 3 * Real.sqrt d := by
    have he : (Real.sqrt d : ℝ) = (3 : ℝ) ^ Real.logb 3 (Real.sqrt d) :=
      (Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hs).symm
    conv_rhs => arg 2; rw [he]
    rw [← Real.rpow_intCast, mul_comm (3 : ℝ), ← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [Int.ceil_lt_add_one (Real.logb 3 (Real.sqrt d))]
  rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith only [hpow]

private theorem quotient_le_euclidean (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) :
    quotientDistBalls F x y ≤ PDE.vecEuclideanNorm (x - y) := by
  classical
  refine (quotientDistBalls_le_paidLength F (P := [x, y]) ⟨rfl, rfl⟩).trans ?_
  rw [paidLength_cons_cons]
  change (if _ then 0 else PDE.vecEuclideanNorm (y - x)) + 0 ≤ _
  rw [add_zero, PDE.vecEuclideanNorm_sub_comm y x]
  split_ifs
  · exact PDE.vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem varpi_one_of_close (hd : 3 ≤ d) (st : State d) {s : ℝ} (hs : 0 < s)
    {z : Fin d → ℤ} {x : PDE.Vec d} (hz : PDE.vecEuclideanNorm (x - latticePoint z) ≤ s / 4) :
    varpiRamp st s z x = 1 := by
  unfold varpiRamp ramp
  have ha := mul_le_mul_of_nonneg_right (inner_factor_ge_quarter hd) hs.le
  have hq := (quotient_le_euclidean
    {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))} x (latticePoint z)).trans hz
  have ht : Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s > 0 := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  rw [min_eq_left, max_eq_right zero_le_one]
  apply (le_div_iff₀ (by linarith only [ht])).2
  linarith only [ha, hq]

/-- A coordinate box of lattice points inside the plateau of the partition ramp. -/
theorem varpiRamp_card_one_of_large_scale (hd : 3 ≤ d) (st : State d) (s : ℝ)
    (hs : 8 * d ≤ s) (x : PDE.Vec d) :
    ∃ Q : Finset (Fin d → ℤ), (1 / (8 * (d : ℝ))) ^ d * s ^ d ≤ Q.card ∧
      ∀ z ∈ Q, varpiRamp st s z x = 1 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  let a : Fin d → ℤ := fun k => ⌊x k⌋
  let t : ℝ := s / (8 * d)
  let m : ℕ := ⌊t⌋₊
  have ht : 1 ≤ t := (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hs)
  have hmt : (m : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  refine ⟨latticeBall a m, ?_, ?_⟩
  · rw [card_latticeBall, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h : 1 / (8 * (d : ℝ)) * s = t := by dsimp [t]; ring
    rw [h]
    linarith only [htm, show 0 ≤ (m : ℝ) by positivity]
  · intro z hz
    rw [latticeBall, Fintype.mem_piFinset] at hz
    apply varpi_one_of_close hd st hspos
    refine (PDE.vecEuclideanNorm_le_sum_abs _).trans ?_
    calc
      ∑ k : Fin d, |(x - latticePoint z) k| ≤ ∑ _k : Fin d, 2 * t := by
        apply Finset.sum_le_sum
        intro k _
        have hlo : (a k : ℝ) - m ≤ z k := by
          exact_mod_cast (Finset.mem_Icc.mp (hz k)).1
        have hhi : (z k : ℝ) ≤ a k + m := by
          exact_mod_cast (Finset.mem_Icc.mp (hz k)).2
        change |x k - (z k : ℝ)| ≤ 2 * t
        exact abs_le.mpr ⟨by linarith only [hhi, Int.floor_le (x k), hmt, ht],
          by linarith only [hlo, Int.lt_floor_add_one (x k), hmt, ht]⟩
      _ = s / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [t]
        field_simp
        ring

/-- At least a dimensional constant times S^d lattice terms equal one at every point
(Section 11), under the stage-scale and hierarchy hypotheses of Section 11. -/
theorem varpiRamp_card_one_lower_bound (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (st : State d) (s : ℝ), IsAdmissibleHierarchy S n st.labels →
      S.r n ≤ s / 1000 → (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ x : PDE.Vec d, ∃ Q : Finset (Fin d → ℤ), c * s ^ d ≤ Q.card ∧
        ∀ z ∈ Q, varpiRamp st s z x = 1 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(1 / (8 * (d : ℝ))) ^ d, by positivity, ?_⟩
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  obtain ⟨N, hN⟩ := hierarchy_scale_threshold (K := K) hα (8 * d) (by positivity) 1 one_pos
  refine ⟨N, fun S hS n st s _ hr _ x => ?_⟩
  have h := hN S hS n
  rw [Real.rpow_one] at h
  exact varpiRamp_card_one_of_large_scale hd st s (by linarith only [hr, h]) x

end IsotropicDrift.Construction
