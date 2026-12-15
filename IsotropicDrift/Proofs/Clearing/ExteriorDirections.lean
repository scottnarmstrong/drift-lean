/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Foundations.GeomGram.SumDirection
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.EarlierNormals
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inward shifts on the exterior of a fixed obstacle -/

public section

open Set PDE Metric IsotropicDrift.Foundations
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem outward_norm_lt {x y e : Vec d} {t : ℝ} (ht : 0 < t)
    (h : 0 < vecDot e (y - x)) :
    vecEuclideanNorm (y - x) < vecEuclideanNorm (y + t • e - x) := by
  have he : vecDot (t • e) (y - x) = t * vecDot e (y - x) := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hsq := vecEuclideanNorm_add_sub_center_sq x y (t • e)
  rw [vecEuclideanNorm_mul_vecDot_radialDir, he] at hsq
  by_contra hn
  have hp := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (le_of_not_gt hn) 2
  linarith only [hsq, hp, mul_pos ht h, sq_nonneg (vecEuclideanNorm (t • e))]

private theorem inwardDirections_exterior_balls (hd : 0 < d) {J : Set (LBall d)}
    (hloc : LocallyFinite (fun B : J => B.val.ball))
    (hpos : ∀ B ∈ J, 0 < B.radius)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (d : ℝ) * ε ≤ 1 / 200)
    (hangle : ∀ B ∈ J, ∀ D ∈ J, B ≠ D → ∀ x ∈ frontier B.ball,
      x ∈ frontier D.ball → |vecDot (radialDir B.center x) (radialDir D.center x)| ≤ ε) :
    Extension.HasLocalInwardDirections (closure (ballsUnion J))ᶜ := by
  classical
  let E := (closure (ballsUnion J))ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hK : closure (ballsUnion J) = ⋃ B : J, closure B.val.ball := by
    unfold ballsUnion
    rw [← iUnion_subtype (· ∈ J) (fun B => B.val.ball), hloc.closure_iUnion]
  intro x hx
  have hxcl : x ∈ closure E := frontier_subset_closure hx
  have hxK : x ∈ closure (ballsUnion J) := by
    rw [hE.frontier_eq] at hx
    by_contra hn
    exact hx.2 hn
  let I := {B : J | x ∈ closure B.val.ball}
  let : Fintype I := (hloc.closure.point_finite x).fintype
  let N (B : I) := radialDir B.val.val.center x
  have hOut {B : LBall d} (hB : B ∈ J) {y : Vec d} (hy : y ∈ closure E) :
      B.radius ≤ vecEuclideanNorm (y - B.center) := by
    have hne : y ∉ B.ball := by
      intro hyd
      obtain ⟨z, hz, hzE⟩ := mem_closure_iff.mp hy B.ball (isOpen_eBall _ _) hyd
      exact hzE (subset_closure (mem_ballsUnion.mpr ⟨B, hB, hz⟩))
    exact le_of_not_gt hne
  have hFront (B : I) : x ∈ frontier B.val.val.ball := by
    change x ∈ frontier (eBall B.val.val.center B.val.val.radius)
    rw [(isOpen_eBall _ _).frontier_eq]
    exact ⟨B.property, not_lt_of_ge (hOut B.val.property hxcl)⟩
  have hUnit (B : I) : vecEuclideanNorm (N B) = 1 :=
    norm_radialDir_of_norm_eq (hpos B.val.val B.val.property)
      (norm_sub_eq_radius_of_mem_frontier (hFront B))
  have hPair : Pairwise fun i j : I => |vecDot (N i) (N j)| ≤ ε := by
    intro i j hne
    exact hangle i.val.val i.val.property j.val.val j.val.property
      (fun he => hne (Subtype.ext (Subtype.ext he))) x (hFront i) (hFront j)
  obtain ⟨B, hBx⟩ := mem_iUnion.mp (hK ▸ hxK)
  let e := normalizedSum N
  have hDot (B : I) : 0 < vecDot e (x - B.val.val.center) := by
    have h := @le_vecDot_normalizedSum_ninetyNine d I _ ⟨⟨B.val, B.property⟩⟩ N hUnit ε hε hPair hsmall B
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    rw [vecDot_comm] at h
    have he := vecEuclideanNorm_mul_vecDot_radialDir B.val.val.center x e
    rw [← he]
    exact mul_pos ((hpos B.val.val B.val.property).trans_le (hOut B.val.property hxcl))
      ((div_pos (by norm_num) hs).trans_le h)
  let V := (⋃ B : {B : J // B ∉ I}, closure B.val.val.ball)ᶜ ∩
    ⋂ B : I, {y : Vec d | 0 < vecDot e (y - B.val.val.center)}
  have hVc : IsClosed (⋃ B : {B : J // B ∉ I}, closure B.val.val.ball) :=
    (hloc.closure.comp_injective Subtype.val_injective).isClosed_iUnion (fun _ => isClosed_closure)
  have hV : IsOpen V := hVc.isOpen_compl.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by
      unfold vecDot
      fun_prop))
  have hxV : x ∈ V := by
    refine ⟨?_, mem_iInter.mpr hDot⟩
    intro hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact i.property hi
  obtain ⟨r, hr, hVr⟩ := Metric.isOpen_iff.mp hV x hxV
  let δ : ℝ := r / (2 * (‖e‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨ball x (r / 2), e, δ, isOpen_ball, mem_ball_self (half_pos hr), hδ, ?_⟩
  rintro y ⟨hyE, hy⟩ t ht htδ
  have hy' := mem_ball.mp hy
  have hyV : y ∈ V := hVr (mem_ball.mpr (by linarith only [hy', hr]))
  have hmove : dist (y + t • e) y = t * ‖e‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have htE := (lt_div_iff₀ (show 0 < 2 * (‖e‖ + 1) by positivity)).mp htδ
  have hh := dist_triangle (y + t • e) y x
  rw [hmove] at hh
  have hy'V : y + t • e ∈ V := hVr (mem_ball.mpr (by linarith only [hh, hy', htE, ht]))
  change y + t • e ∉ closure (ballsUnion J)
  rw [hK]
  intro hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hc
  by_cases hiI : i ∈ I
  · have hpos' := (mem_iInter.mp hyV.2 ⟨i, hiI⟩ : 0 < vecDot e (y - i.val.center))
    have hR := ((closure_ball_eq_closedEBall (hpos i.val i.property)) ▸ hi :
      y + t • e ∈ closedEBall i.val.center i.val.radius)
    exact (hOut i.property hyE).not_gt ((outward_norm_lt ht hpos').trans_le hR)
  · exact hy'V.1 (mem_iUnion.mpr ⟨⟨i, hiI⟩, hi⟩)

/-- The physical exterior has the inward translations used in the cutoff
density step of both parts of p.clearing (Section 8). -/
theorem clearing_fixed_exterior_inward {p : ConstructionParams d} {n : ℕ} {Bs : Set (Label d)}
    (hd : 3 ≤ d) (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1) :
    Extension.HasLocalInwardDirections (obstacleSet Bs)ᶜ := by
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  let J := obstacleBalls t L
  have hinj : Set.InjOn LBall.label J :=
    (fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs).2.2.1.1
  have hloc := locallyFinite_retained_of_injOn hd hH hL hA ht ht' (subset_refl J) hinj
  have hp (B : LBall d) (hB : B ∈ J) := retained_member_pos hd hH hL ht ht' hB
  have he : ballsSet (retainedLabels t L) = ballsUnion J := by
    ext x
    simp only [ballsSet, mem_iUnion, mem_ballsUnion]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, hx⟩
    · rintro ⟨B, hB, hx⟩
      exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩
  rw [obstacleSet, he]
  apply inwardDirections_exterior_balls (by omega) hloc hp (ε := 5 * gHole p.S) (by positivity)
    (by linarith only [hgs, hg])
  intro B hB D hD hne x hx hx'
  have higher {C : LBall d} (hC : C ∈ J) : C ∈ higherRetained t L 0 := by
    have hβ := (retained_member_bounds hd hH hL hA ht ht' hC).1
    exact ⟨hC, (by omega : 0 < 9).trans_le (hH.1.1 _ hβ).2.1⟩
  apply near_normal_dot_of_earlier_births hd hH hL hA ht ht' hsep hm hg.le
    ((small_gHole hg hgs).trans (by norm_num))
    (hinj.mono fun _ h => h.1) ?_ (higher hB) (higher hD) hne hx hx'
  · rw [sub_self, vecEuclideanNorm_zero_vec]
    exact mul_nonneg (by positivity) (le_min (hp _ hB).le (hp _ hD).le)
  · intro c hc _ Q hQ hnear
    exact ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q hQ hnear).2.1

end IsotropicDrift.Construction
