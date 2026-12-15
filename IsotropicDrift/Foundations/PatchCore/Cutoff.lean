/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.HarnackTools.Ramp
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic

/-!
# The quotient cutoffs for the compact correction

Basic estimates for the cutoff in Section 11.
-/

public section

open Set

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {H : Set (Label d)} {D D' : Hole d}

private theorem ramp_eq_harnackRamp (a b t : ℝ) (hab : a < b) :
    Construction.ramp a b t = HarnackTools.ramp a b t := by
  unfold Construction.ramp HarnackTools.ramp
  by_cases ht : b ≤ t
  · rw [max_eq_right (sub_nonpos.mpr ht), zero_div, min_eq_right zero_le_one]
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le))
  · have ht' : 0 ≤ b - t := sub_nonneg.mpr (le_of_not_ge ht)
    rw [max_eq_left ht', max_eq_right (le_min zero_le_one (div_nonneg ht' (sub_pos.mpr hab).le))]

private theorem quotient_dist_le_euclidean (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls F x y ≤ vecEuclideanNorm (x - y) := by
  classical
  refine (quotientDistBalls_le_paidLength F (P := [x, y]) ⟨rfl, rfl⟩).trans ?_
  rw [paidLength_cons_cons]
  change (if _ then 0 else vecEuclideanNorm (y - x)) + 0 ≤ _
  rw [add_zero, vecEuclideanNorm_sub_comm y x]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem abs_quotient_dist_sub_le (F : Set (Vec d × ℝ)) (x y z : Vec d) :
    |quotientDistBalls F x z - quotientDistBalls F y z| ≤ vecEuclideanNorm (x - y) := by
  classical
  have hprefix (u v : Vec d) :
      quotientDistBalls F u z - quotientDistBalls F v z ≤ vecEuclideanNorm (u - v) := by
    apply sub_le_iff_le_add.mpr
    refine (quotientDistBalls_le_prefix F u v z).trans (add_le_add_left ?_ _)
    rw [vecEuclideanNorm_sub_comm u v]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  rw [abs_sub_le_iff]
  exact ⟨hprefix x y, (hprefix y x).trans_eq (vecEuclideanNorm_sub_comm y x)⟩

/-- The cutoff values in Section 11 lie in the unit interval. -/
theorem holeCutoff_nonneg_le_one (x : Vec d) :
    0 ≤ holeCutoff p H D x ∧ holeCutoff p H D x ≤ 1 := by
  unfold holeCutoff
  rw [ramp_eq_harnackRamp _ _ _ (by norm_num)]
  exact ⟨HarnackTools.ramp_nonneg _ _ _ (by norm_num), HarnackTools.ramp_le_one _ _ _⟩

/-- The plateau of the cutoff contains the ball of radius `1.21 R` in Section 11. -/
theorem holeCutoff_eq_one_of_mem_eBall (hR : 0 < D.rootRadius)
    {x : Vec d} (hx : x ∈ eBall D.rootCenter (1.21 * D.rootRadius)) :
    holeCutoff p H D x = 1 := by
  unfold holeCutoff
  rw [ramp_eq_harnackRamp _ _ _ (by norm_num)]
  apply HarnackTools.ramp_eq_one (by norm_num)
  exact (div_le_iff₀ hR).mpr ((quotient_dist_le_euclidean _ _ _).trans (le_of_lt hx))

/-- Euclidean Lipschitz bound for the cutoff in Section 11. -/
theorem abs_holeCutoff_sub_le (hR : 0 < D.rootRadius) (x y : Vec d) :
    |holeCutoff p H D x - holeCutoff p H D y| ≤
      (7 / D.rootRadius) * vecEuclideanNorm (x - y) := by
  unfold holeCutoff
  rw [ramp_eq_harnackRamp _ _ _ (by norm_num), ramp_eq_harnackRamp _ _ _ (by norm_num)]
  refine (HarnackTools.abs_ramp_sub_le _ _ _ _ (by norm_num)).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hR]
  calc
    _ ≤ vecEuclideanNorm (x - y) / D.rootRadius / (1.37 - 1.21) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (abs_quotient_dist_sub_le _ x y _) hR.le) (by norm_num)
    _ = ((1.37 - 1.21 : ℝ)⁻¹ / D.rootRadius) * vecEuclideanNorm (x - y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hR.le)
      (vecEuclideanNorm_nonneg _)

/-- The cutoff in Section 11 is constant on the closed ball of radius
`1.65 R'` for any lower generation hole. -/
theorem holeCutoff_eq_of_mem_lower_closedEBall
    (hD' : D' ∈ holes p H) (hgen : holeGen p H D' < holeGen p H D)
    {x y : Vec d} (hx : x ∈ closedEBall D'.rootCenter (1.65 * D'.rootRadius))
    (hy : y ∈ closedEBall D'.rootCenter (1.65 * D'.rootRadius)) :
    holeCutoff p H D x = holeCutoff p H D y := by
  classical
  let F : Set (Vec d × ℝ) :=
    {q | ∃ E ∈ holes p H, holeGen p H E < holeGen p H D ∧
      q = (E.rootCenter, 1.65 * E.rootRadius)}
  have hmem : (D'.rootCenter, 1.65 * D'.rootRadius) ∈ F := ⟨D', hD', hgen, rfl⟩
  have h₁ := quotientDistBalls_le_prefix F x y D.rootCenter
  have h₂ := quotientDistBalls_le_prefix F y x D.rootCenter
  rw [ite_eq_left ⟨_, hmem, hx, hy⟩, zero_add] at h₁
  rw [ite_eq_left ⟨_, hmem, hy, hx⟩, zero_add] at h₂
  unfold holeCutoff
  change Construction.ramp _ _ (quotientDistBalls F x _ / _) =
    Construction.ramp _ _ (quotientDistBalls F y _ / _)
  rw [le_antisymm h₁ h₂]

end IsotropicDrift.Foundations.PatchCore
