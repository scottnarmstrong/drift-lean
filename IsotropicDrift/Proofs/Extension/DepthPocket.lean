/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Attachment
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.Decision
import Mathlib.Tactic.NormNum.RealSqrt
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import PDEFoundation.Ambient.Basis
import Mathlib.Tactic.Linarith

/-!
# An outward pocket near a retained ball

The pocket used at Section 8 avoids the current and all older generations.
The lower generations are removed by their volume estimate.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem one_le_sqrt_dim (hd : 1 ≤ d) : 1 ≤ Real.sqrt (d : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hd)

private theorem depth_pocket_radius_le (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) :
    b / (100 * Real.sqrt (d : ℝ)) ≤ b / 100 := by
  apply div_le_div_of_nonneg_left hb.le (by norm_num)
  exact le_mul_of_one_le_right (by norm_num) (one_le_sqrt_dim (by omega))

private theorem depth_pocket_radius_lt_shift (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) :
    b / (100 * Real.sqrt (d : ℝ)) < 1.025 * b / Real.sqrt (2 * ((d : ℝ) + 1)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : Real.sqrt (2 * ((d : ℝ) + 1)) ≤ 2 * Real.sqrt (d : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hd'])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hs₀ : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith only [hd'])
  have ht₀ : 0 < Real.sqrt (2 * ((d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have h := div_le_div_of_nonneg_left (show 0 ≤ 1.025 * b by positivity) ht₀ hs
  have h' : b / (100 * Real.sqrt (d : ℝ)) < 1.025 * b / (2 * Real.sqrt (d : ℝ)) := by
    have hc : b / 100 < 1.025 * b / 2 := by linarith only [hb]
    simpa only [div_div] using div_lt_div_of_pos_right hc hs₀
  exact h'.trans_le h

/-- A ball lies outside the supporting hyperplane at an exterior base
point when the normal projection of its displacement exceeds its radius. -/
theorem not_mem_eBall_of_outward_shift {p y c u : Vec d} {b m ρ : ℝ}
    (hb : 0 < b) (hpc : b ≤ vecEuclideanNorm (p - c))
    (hproj : (ρ * vecEuclideanNorm (p - c)) < m * vecDot (p - c) u)
    (hy : y ∈ eBall (p + m • u) ρ) : y ∉ eBall c b := by
  let v := y - (p + m • u)
  let w := p - c
  have hv : vecEuclideanNorm v < ρ := hy
  have hw : 0 < vecEuclideanNorm w := hb.trans_le hpc
  have hdot : - (ρ * vecEuclideanNorm w) < vecDot v w := by
    have hm := neg_abs_le (vecDot v w)
    have hcs := (abs_vecDot_le_vecEuclideanNorm_mul v w).trans_lt
      (mul_lt_mul_of_pos_right hv hw)
    linarith only [hm, hcs]
  have hwv : y - c = w + (m • u + v) := by dsimp [w, v]; abel
  have hpv : 0 < vecDot w (m • u + v) := by
    rw [vecDot_eq_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← vecDot_eq_dotProduct, ← vecDot_eq_dotProduct, vecDot_comm w v]
    linarith only [hproj, hdot]
  have hs : b ^ 2 ≤ vecEuclideanNorm w ^ 2 := pow_le_pow_left₀ hb.le hpc 2
  have hy_sq : b ^ 2 ≤ vecEuclideanNorm (y - c) ^ 2 := by
    rw [hwv, vecEuclideanNorm_add_sq]
    linarith only [hs, hpv, sq_nonneg (vecEuclideanNorm (m • u + v))]
  exact not_lt_of_ge (le_of_pow_le_pow_left₀ two_ne_zero (vecEuclideanNorm_nonneg _) hy_sq)

private theorem depth_pocket_self (hd : 3 ≤ d) (B : LBall d) (hb : 0 < B.radius)
    {u : Vec d} (hu : vecEuclideanNorm u = 1) :
    eBall (B.center + (1.025 * B.radius) • u) (B.radius / (100 * Real.sqrt d)) ⊆
      eBall B.center (1.1 * B.radius) ∩ B.ballᶜ := by
  let z := B.center + (1.025 * B.radius) • u
  have hz : vecEuclideanNorm (z - B.center) = 1.025 * B.radius := by
    dsimp only [z]
    rw [add_sub_cancel_left, vecEuclideanNorm_smul, hu, mul_one, abs_of_nonneg (by positivity)]
  intro y hy
  have hy' : vecEuclideanNorm (y - z) < B.radius / (100 * Real.sqrt d) := hy
  have h₁ := norm_sub_le_path y z B.center
  have h₂ := norm_sub_le_path z y B.center
  rw [vecEuclideanNorm_sub_comm z y, hz] at h₂
  rw [hz] at h₁
  have hr := depth_pocket_radius_le hd hb
  exact ⟨by change vecEuclideanNorm (y - B.center) < _; linarith only [h₁, hr, hy', hb],
    by change ¬ vecEuclideanNorm (y - B.center) < _; linarith only [h₂, hr, hy', hb]⟩

private theorem depth_pocket_avoids_higher (hd : 3 ≤ d) {Bs : Set (LBall d)} {B : LBall d}
    (hb : 0 < B.radius) (hpos : ∀ D ∈ Bs, 0 < D.radius)
    (h : IsRootBall Bs B ∨ ∃ (P : Set (LBall d)) (u : Vec d),
      IsAttachedVia 0 Bs B P u ∧
        ∀ j ∈ P, vecEuclideanNorm (B.center - j.center) = j.radius) :
    ∃ z, eBall z (B.radius / (100 * Real.sqrt d)) ⊆
      eBall B.center (1.1 * B.radius) ∩ B.ballᶜ ∧
      Disjoint (eBall z (B.radius / (100 * Real.sqrt d))) (higherUnion Bs B.label.generation) := by
  rcases h with hroot | ⟨P, u, hu, hinc⟩
  · let i : Fin d := ⟨0, by omega⟩
    let u := basisVec i
    have hu : vecEuclideanNorm u = 1 := vecEuclideanNorm_basisVec i
    refine ⟨B.center + (1.025 * B.radius) • u, depth_pocket_self hd B hb hu, ?_⟩
    refine Disjoint.mono_left ?_ (Set.disjoint_iff_inter_eq_empty.mpr hroot)
    intro y hy
    change vecEuclideanNorm (y - B.center) < 2.4 * B.radius
    have hh : vecEuclideanNorm (y - B.center) < 1.1 * B.radius :=
      (depth_pocket_self hd B hb hu hy).1
    linarith only [hh, hb]
  · refine ⟨B.center + (1.025 * B.radius) • u, depth_pocket_self hd B hb hu.2.2.1, ?_⟩
    apply Set.disjoint_left.mpr
    intro y hy hY
    have hsmall : y ∈ eBall B.center (2 * B.radius) := by
      change vecEuclideanNorm (y - B.center) < 2 * B.radius
      have hh : vecEuclideanNorm (y - B.center) < 1.1 * B.radius :=
        (depth_pocket_self hd B hb hu.2.2.1 hy).1
      linarith only [hh, hb]
    have hY' : y ∈ eBall B.center (2 * B.radius) ∩ higherUnion Bs B.label.generation := ⟨hsmall, hY⟩
    rw [hu.2.2.2.1] at hY'
    obtain ⟨j, hj, hyj⟩ := mem_ballsUnion.mp hY'.2
    have hj₀ := hpos j (hu.2.1 j hj).1
    have hp := (hu.2.2.2.2 j hj).2.1
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1.025 * B.radius by positivity)
    have hr := depth_pocket_radius_lt_shift hd hb
    have hpr : B.radius / (100 * Real.sqrt (d : ℝ)) * vecEuclideanNorm (B.center - j.center) <
        (1.025 * B.radius) * vecDot (B.center - j.center) u := by
      have hh := mul_lt_mul_of_pos_right hr hj₀
      rw [hinc j hj] at hp' ⊢
      refine hh.trans_le ?_
      calc
        _ = (1.025 * B.radius) * (j.radius / Real.sqrt (2 * ((d : ℝ) + 1))) := by ring
        _ ≤ _ := hp'
    exact not_mem_eBall_of_outward_shift hj₀ (hinc j hj).ge hpr hy hyj

variable {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

/-- The depth pocket misses every retained ball of at least the given
generation. The radius and the distance bound have the proportions of Section 8. -/
theorem retained_depth_pocket (hd : 3 ≤ d)
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) :
    ∃ z, eBall z (B.radius / (100 * Real.sqrt d)) ⊆ eBall B.center (1.1 * B.radius) ∧
      Disjoint (eBall z (B.radius / (100 * Real.sqrt d)))
        (ballsUnion {D ∈ obstacleBalls t L | B.label.generation ≤ D.label.generation}) := by
  let Bs := obstacleBalls t L
  have hpos : ∀ D ∈ Bs, 0 < D.radius := fun _ hD => retained_member_pos hd hH hL ht ht' hD
  have hb := hpos B hB
  have hgeom : IsRootBall Bs B ∨ ∃ (P : Set (LBall d)) (u : Vec d),
      IsAttachedVia 0 Bs B P u ∧ ∀ j ∈ P, vecEuclideanNorm (B.center - j.center) = j.radius := by
    obtain ⟨Q, hQ, rfl⟩ := hB
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
    rcases ho.2.2 with ⟨hfar, hr⟩ | ⟨hnear, _, _, hstr, _, _⟩
    · exact Or.inl (root_of_far_outcome (list_radius_pos hH hL hc) ht' ho.1 hfar hr)
    · obtain ⟨u, hu⟩ := attached_via_parents_of_outcome hd hH hL hA ht ht' hsep hm hg hgs hc ho hnear
      exact Or.inr ⟨Q.parents, u, hu, fun j hj =>
        (mem_ball_frontier_iff (hpos j (hu.2.1 j hj).1)).mp
          (mem_iInter₂.mp hstr.2 j hj)⟩
  obtain ⟨z, hz, hdis⟩ := depth_pocket_avoids_higher hd hb hpos hgeom
  have hinj := (fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs).2.2.1.1
  refine ⟨z, fun y hy => (hz hy).1, Set.disjoint_left.mpr ?_⟩
  intro y hy hY
  obtain ⟨D, hD, hyD⟩ := mem_ballsUnion.mp hY
  rcases hD.2.eq_or_lt with he | hlt
  · by_cases hDB : B = D
    · exact (hz hy).2 (hDB.symm ▸ hyD)
    · have hlabel : B.label ≠ D.label := fun heq => hDB (hinj hB hD.1 heq)
      have hs := retained_centers_separated hd hH hL hA ht ht' hsep hB hD.1 hlabel he
      have h₁ : vecEuclideanNorm (y - B.center) < 1.1 * B.radius := (hz hy).1
      have h₂ : vecEuclideanNorm (y - D.center) < D.radius := hyD
      have ht := norm_sub_le_path B.center y D.center
      rw [vecEuclideanNorm_sub_comm B.center y] at ht
      linarith only [hs, h₁, h₂, ht, hb, hpos D hD.1]
  · exact Set.disjoint_left.mp hdis hy (mem_ballsUnion.mpr ⟨D, ⟨hD.1, hlt⟩, hyD⟩)

end IsotropicDrift.Construction

end
