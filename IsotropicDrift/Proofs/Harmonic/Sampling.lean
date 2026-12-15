/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Weights
public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Harmonic.SamplingRamp
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-! # The finite sampling family in harmonic approximation -/

public section

open Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening

variable {d : ℕ}

private theorem closedEBall_eq_native (z : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    closedEBall z r = euclideanClosedBall z r :=
  Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm

private theorem round_mem_closedEBall {z y : Vec d} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ euclideanBall z r) : y ∈ closedEBall z r :=
  ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hy).le

/-- Inflate the actual retained radii by 1.5 for the sampling balls at
Section 8. The slope 3 / a is 4.5 divided by the sampling radius. -/
theorem exists_harmonicSamplingFamily {ι : Type*} [Finite ι] {Ω : Set (Vec d)}
    (B : ι → LBall d) (hr : ∀ i, 0 < (B i).radius)
    (hΩ : ∀ i, closure (euclideanBall (B i).center (1.5 * (B i).radius)) ⊆ Ω)
    (hsep : ∀ i j, i ≠ j → (B i).label.generation = (B j).label.generation →
      2 * ((B i).radius + (B j).radius) ≤ vecEuclideanNorm ((B i).center - (B j).center))
    (hsmall : ∀ i j, (B j).label.generation < (B i).label.generation →
      1.5 * (B j).radius ≤ 0.044 * (B i).radius)
    (hpaid : ∀ (I : Set ι) (x y : Vec d) (P : List (Vec d)), IsPolygonPath x y P →
      let F := ballsOfList ((fun i => (B i).dilate 1.5) '' I)
      10 * meetingRadius F univ ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) →
      0.76 * vecEuclideanNorm (x - y) ≤ paidLength F P) :
    ∃ A : SamplingFamily d ι Ω 4.5, ∀ i, A.center i = (B i).center ∧
      A.radius i = 1.5 * (B i).radius ∧ A.generation i = (B i).label.generation ∧
      A.core i = closedEBall (B i).center (B i).radius := by
  classical
  let I (i : ι) := {j : ι | (B j).label.generation < (B i).label.generation}
  let L (i : ι) := (fun j => (B j).dilate 1.5) '' I i
  let F (i : ι) := ballsOfList (L i)
  have hF (i : ι) : IsLocallyFiniteBalls (F i) := by
    intro E _
    exact (((Set.toFinite (I i)).image _).image _).subset fun _ hy => hy.1
  have hR (i : ι) : meetingRadius (F i) univ ≤ ENNReal.ofReal (0.044 * (B i).radius) := by
    apply iSup₂_le
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (hsmall i j hj)
  have hTen (i : ι) : 10 * meetingRadius (F i) univ ≤ ENNReal.ofReal (0.44 * (B i).radius) := calc
    _ ≤ 10 * ENNReal.ofReal (0.044 * (B i).radius) := mul_le_mul_right (hR i) _
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
  choose ζ hζ hcore hlip hconst hsupp using fun i =>
    exists_harmonicSamplingRamp (F i) (hF i) (B i).center (hr i) (hTen i)
      (hpaid (I i))
  refine ⟨{
    center := fun i => (B i).center
    radius := fun i => 1.5 * (B i).radius
    generation := fun i => (B i).label.generation
    cutoff := ζ
    core := fun i => closedEBall (B i).center (B i).radius
    radius_pos := fun i => mul_pos (by norm_num) (hr i)
    closure_subset := hΩ
    disjoint_same := ?_
    cutoff_nonneg := fun i y => (hζ i y).1
    cutoff_le_one := fun i y => (hζ i y).2
    support_subset := ?_
    compact_support := ?_
    core_measurable := ?_
    core_subset := ?_
    cutoff_eq_one := hcore
    cutoff_lipschitz := ?_
    cutoff_const := ?_ }, fun i => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro i j hij hg
    apply disjoint_left.mpr
    intro y hi hj
    have hi' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hr i))).mp hi
    have hj' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hr j))).mp hj
    have ht := vecEuclideanNorm_add_le ((B i).center - y) (y - (B j).center)
    rw [show (B i).center - y + (y - (B j).center) = (B i).center - (B j).center by abel,
      vecEuclideanNorm_sub_comm (B i).center y] at ht
    linarith only [hi', hj', hsep i j hij hg, ht, hr i, hr j]
  · intro i y hy
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hr i))).mpr
    exact (hsupp i hy : vecEuclideanNorm (y - (B i).center) ≤ 1.44 * (B i).radius).trans_lt
      (by linarith only [hr i])
  · intro i
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.44) (hr i).le
    refine (isCompact_euclideanClosedBall (B i).center h).of_isClosed_subset isClosed_closure ?_
    exact (hsupp i).trans (closedEBall_eq_native _ h).le
  · intro i
    rw [closedEBall_eq_native _ (hr i).le]
    exact (isClosed_euclideanClosedBall _ _).measurableSet
  · intro i y hy
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hr i))).mpr
    exact (hy : vecEuclideanNorm (y - (B i).center) ≤ (B i).radius).trans_lt
      (by linarith only [hr i])
  · intro i x y
    have hc : 4.5 / (1.5 * (B i).radius) = 3 / (B i).radius := by field_simp; norm_num
    rw [hc]
    exact hlip i x y
  · intro i j hj
    have hmem : ((B j).center, 1.5 * (B j).radius) ∈ F i :=
      ⟨(B j).dilate 1.5, ⟨j, hj, rfl⟩, rfl⟩
    have hcenter : (B j).center ∈ closedEBall (B j).center (1.5 * (B j).radius) := by
      change vecEuclideanNorm ((B j).center - (B j).center) ≤ _
      rw [sub_self]
      exact (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0).le.trans
        (mul_pos (by norm_num) (hr j)).le
    exact ⟨ζ i (B j).center, fun x hx =>
      hconst i _ hmem x (round_mem_closedEBall (mul_pos (by norm_num) (hr j)) hx) _ hcenter⟩

end IsotropicDrift.Construction

end
