/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Tactic.Linarith

/-! # The obstacle cutoff and its support -/

public section

open PDE Set
open scoped NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem cutoff_le_add {ι : Type*} (I : Finset ι) (c : ι → Vec d)
    (a : ι → ℝ) (x y : Vec d) :
    (obstacleCutoff I c a x : ℝ) ≤ obstacleCutoff I c a y + vecEuclideanNorm (x - y) / 8 := by
  let T : ℝ := vecEuclideanNorm (x - y) / 8
  have hT : 0 ≤ T := div_nonneg (vecEuclideanNorm_nonneg _) (by norm_num)
  let M := obstacleCutoff I c a y + Real.toNNReal T
  have hM : ((M : ℝ≥0) : ℝ) = obstacleCutoff I c a y + T := by
    dsimp only [M]
    rw [NNReal.coe_add, Real.coe_toNNReal _ hT]
  rw [← hM]
  apply NNReal.coe_mono
  unfold obstacleCutoff
  refine Finset.sup_le fun i hi => ?_
  let p := fun z => ((1 / 50 : ℝ) * a i - roundInfDist z (eBall (c i) (a i))) / 8
  have hdist : roundInfDist y (eBall (c i) (a i)) ≤
      roundInfDist x (eBall (c i) (a i)) + vecEuclideanNorm (x - y) := by
    unfold roundInfDist
    rw [vecEuclideanNorm_sub_comm x y, ← dist_toHilbert_eq]
    exact Metric.infDist_le_infDist_add_dist
  have hstep : p x ≤ p y + T := by
    dsimp only [p, T]
    linarith only [hdist]
  change Real.toNNReal (p x) ≤ M
  exact (Real.toNNReal_mono hstep).trans (Real.toNNReal_add_le.trans
    (add_le_add_left (Finset.le_sup (f := fun j => Real.toNNReal
      (((1 / 50 : ℝ) * a j - roundInfDist y (eBall (c j) (a j))) / 8)) hi) _))

/-- The one-eighth Lipschitz bound for the cutoff in Section 8. -/
theorem obstacle_cutoff_lipschitz {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) (x y : Vec d) :
    |(obstacleCutoff I c a x : ℝ) - obstacleCutoff I c a y| ≤ vecEuclideanNorm (x - y) / 8 := by
  have hxy := cutoff_le_add I c a x y
  have hyx := cutoff_le_add I c a y x
  rw [vecEuclideanNorm_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩

/-- The support criterion in Section 8. -/
theorem obstacle_cutoff_pos_iff {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) (x : Vec d) :
    0 < obstacleCutoff I c a x ↔
      ∃ i ∈ I, roundInfDist x (eBall (c i) (a i)) < (1 / 50 : ℝ) * a i := by
  unfold obstacleCutoff
  rw [Finset.lt_sup_iff]
  simp only [Real.toNNReal_pos, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 8), sub_pos]

/-- The p.fixed buffer of Section 7 makes the cutoff vanish off the
outer obstacle (Section 8). -/
theorem obstacle_cutoff_eq_zero {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) {x : Vec d}
    (hbuffer : ∀ i ∈ I, (1 / 50 : ℝ) * a i ≤ roundInfDist x (eBall (c i) (a i))) :
    obstacleCutoff I c a x = 0 := by
  apply le_antisymm ?_ bot_le
  apply not_lt.mp
  change ¬ 0 < obstacleCutoff I c a x
  rw [obstacle_cutoff_pos_iff]
  rintro ⟨i, hi, hlt⟩
  exact hlt.not_ge (hbuffer i hi)

end IsotropicDrift.Foundations.GradientCore

end
