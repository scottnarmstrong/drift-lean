/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.Extension.DensityAngles
import IsotropicDrift.Proofs.Extension.DensitySelection
import IsotropicDrift.Proofs.Extension.DepthPocket
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Foundations.GeomGram.SumDirection
import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Ambient.Basis
import Mathlib.Tactic.Linarith

/-!
# An outward pocket in the selected observation ball

The normalized sum of the big-ball normals gives a common outward
direction at the observation center, as in Section 8.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem big_pair_normals {Bs : Set (LBall d)} {z : Vec d} {r H g R : ℝ}
    (hr : 0 < r) (hH : 4 ≤ H) (hg₁ : g ≤ 1) (hR : 2 ≤ R)
    (hsmall : 2 * g + 4 / H ≤ 1 / (10 * (d : ℝ)))
    (hpos : ∀ B ∈ Bs, 0 < B.radius)
    (hout : ∀ B ∈ Bs, B.radius ≤ vecEuclideanNorm (z - B.center))
    (hgap : ∀ B ∈ Bs, ∀ D ∈ Bs, B.label.generation < D.label.generation → B.radius ≤ g * D.radius)
    (hsep : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center))
    (hinc : ∀ B ∈ Bs, ∀ D ∈ Bs, B.label.generation < D.label.generation →
      (eBall B.center (2 * B.radius) ∩ closure D.ball).Nonempty →
        vecEuclideanNorm (B.center - D.center) = D.radius)
    {B D : LBall d} (hB : B ∈ Bs) (hD : D ∈ Bs) (hne : B ≠ D)
    (hBm : (closure B.ball ∩ eBall z r).Nonempty)
    (hDm : (closure D.ball ∩ eBall z r).Nonempty)
    (hBb : H * r < B.radius) (hDb : H * r < D.radius) :
    |vecDot (radialDir B.center z) (radialDir D.center z)| ≤ 1 / (10 * (d : ℝ)) := by
  have hH₀ : 0 < H := by linarith only [hH]
  have hFour {D : LBall d} (hb : H * r < D.radius) : r ≤ D.radius / 4 := by
    linarith only [hb, mul_le_mul_of_nonneg_right hH hr.le]
  have hNear {D : LBall d} (hD : D ∈ Bs) (hm : (closure D.ball ∩ eBall z r).Nonempty) :
      |vecEuclideanNorm (z - D.center) - D.radius| ≤ r := by
    have h₁ := hout _ hD
    have h₂ := retained_center_dist_lt_of_contact (hpos _ hD) hm
    exact abs_le.mpr ⟨by linarith only [h₁, hr], by linarith only [h₂]⟩
  have hOrdered {B D : LBall d} (hB : B ∈ Bs) (hD : D ∈ Bs)
      (hj : B.label.generation < D.label.generation)
      (hBm : (closure B.ball ∩ eBall z r).Nonempty)
      (hDm : (closure D.ball ∩ eBall z r).Nonempty) (hBb : H * r < B.radius) :
      |vecDot (radialDir B.center z) (radialDir D.center z)| ≤ 1 / (10 * (d : ℝ)) := by
    have hb := hpos _ hB
    have hd := hpos _ hD
    have hrad : B.radius / D.radius ≤ g := (div_le_iff₀ hd).mpr (hgap _ hB _ hD hj)
    have horder := (hgap _ hB _ hD hj).trans (mul_le_of_le_one_left hd.le hg₁)
    have hratio : r / B.radius ≤ 1 / H := (div_le_div_iff₀ hb hH₀).mpr (by linarith only [hBb])
    obtain ⟨x, hxD, hxz⟩ := hDm
    have hx : vecEuclideanNorm (x - z) < r := hxz
    have hdist := norm_sub_le_path x z B.center
    have hBm' := retained_center_dist_lt_of_contact hb hBm
    have hm : (eBall B.center (2 * B.radius) ∩ closure D.ball).Nonempty := by
      refine ⟨x, ?_, hxD⟩
      change vecEuclideanNorm (x - B.center) < 2 * B.radius
      linarith only [hx, hdist, hBm', hFour hBb, hb]
    apply (abs_ext_radialNormal_dot_le_of_incidence hb horder hr.le (hFour hBb)
      (hNear hB hBm) (hNear hD ⟨x, hxD, hxz⟩) (hinc _ hB _ hD hj hm)).trans
    calc
      _ ≤ 2 * g + 4 * (1 / H) := by linarith only [hrad, hratio]
      _ = 2 * g + 4 / H := by ring
      _ ≤ _ := hsmall
  rcases lt_trichotomy B.label.generation D.label.generation with hlt | heq | hgt
  · exact hOrdered hB hD hlt hBm hDm hBb
  · exfalso
    have h₁ := norm_sub_le_path B.center z D.center
    rw [vecEuclideanNorm_sub_comm B.center z] at h₁
    have h₂ := hsep _ hB _ hD hne heq
    have h₃ := mul_le_mul_of_nonneg_right hR (add_nonneg (hpos _ hB).le (hpos _ hD).le)
    have h₄ := retained_center_dist_lt_of_contact (hpos _ hB) hBm
    have h₅ := retained_center_dist_lt_of_contact (hpos _ hD) hDm
    linarith only [h₁, h₂, h₃, h₄, h₅, hFour hBb, hFour hDb, hr]
  · rw [vecDot_comm]
    exact hOrdered hD hB hgt hDm hBm hDb

/-- Only finitely many closed retained balls meet a bounded observation ball. -/
theorem finite_retained_contacts {Bs : Set (LBall d)}
    (hloc : LocallyFinite (fun B : Bs => B.val.ball))
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    {B : Bs | (closure B.val.ball ∩ eBall z r).Nonempty}.Finite := by
  have hcompact := isCompact_euclideanClosedBall z hr.le
  apply (hloc.closure.finite_nonempty_inter_compact hcompact).subset
  intro B hB
  apply hB.mono
  rw [GoodLambda.eBall_eq_roundBall z hr]
  exact inter_subset_inter_right _ (euclideanBall_subset_euclideanClosedBall z r)

/-- A pocket of radius `r / (8 √d)` in the observation ball avoids the
closures of all the big balls. -/
theorem exists_big_ball_free_pocket (hd : 3 ≤ d) {Bs : Set (LBall d)} {z : Vec d} {r H g R : ℝ}
    (hr : 0 < r) (hH : 4 ≤ H) (hg₁ : g ≤ 1) (hR : 2 ≤ R)
    (hsmall : 2 * g + 4 / H ≤ 1 / (10 * (d : ℝ)))
    (hpos : ∀ B ∈ Bs, 0 < B.radius)
    (hout : ∀ B ∈ Bs, B.radius ≤ vecEuclideanNorm (z - B.center))
    (hloc : LocallyFinite (fun B : Bs => B.val.ball))
    (hgap : ∀ B ∈ Bs, ∀ D ∈ Bs, B.label.generation < D.label.generation → B.radius ≤ g * D.radius)
    (hsep : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center))
    (hinc : ∀ B ∈ Bs, ∀ D ∈ Bs, B.label.generation < D.label.generation →
      (eBall B.center (2 * B.radius) ∩ closure D.ball).Nonempty →
        vecEuclideanNorm (B.center - D.center) = D.radius) :
    ∃ c : Vec d, eBall c (r / (8 * Real.sqrt d)) ⊆ eBall z r ∧
      ∀ B ∈ Bs, H * r < B.radius →
        Disjoint (eBall c (r / (8 * Real.sqrt d))) (closure B.ball) := by
  classical
  let T := {B : Bs | (closure B.val.ball ∩ eBall z r).Nonempty ∧ H * r < B.val.radius}
  have hT : T.Finite := (finite_retained_contacts hloc z hr).subset (fun _ h => h.1)
  let : Fintype T := hT.fintype
  let normal (B : T) := radialDir B.val.val.center z
  have hunit (B : T) : vecEuclideanNorm (normal B) = 1 := by
    have hn := (hpos B.val.val B.val.property).trans_le (hout _ B.val.property)
    simp only [normal, radialDir, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hs : (d : ℝ) * (1 / (10 * (d : ℝ))) ≤ 1 / 10 := by
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    field_simp [hd₀.ne']; norm_num
  have hpair : Pairwise fun i j : T => |vecDot (normal i) (normal j)| ≤ 1 / (10 * (d : ℝ)) := by
    intro i j hij
    exact big_pair_normals hr hH hg₁ hR hsmall hpos hout hgap hsep hinc i.val.property j.val.property
      (fun he => hij (Subtype.ext (Subtype.ext he))) i.property.1 j.property.1 i.property.2 j.property.2
  obtain ⟨v, hv, hdot⟩ : ∃ v : Vec d, vecEuclideanNorm v = 1 ∧
      ∀ B : T, (85 / 100 : ℝ) / Real.sqrt d ≤ vecDot (normal B) v := by
    by_cases hT' : Nonempty T
    · let : Nonempty T := hT'
      have hε : 0 ≤ (1 : ℝ) / (10 * (d : ℝ)) := by positivity
      exact ⟨normalizedSum normal,
        (le_vecDot_normalizedSum_of_dim normal hunit hε hpair hs (by norm_num)).2.1,
        le_vecDot_normalizedSum_eightyFive normal hunit hε hpair hs⟩
    · let i : Fin d := ⟨0, by omega⟩
      exact ⟨basisVec i, vecEuclideanNorm_basisVec i, fun B => (hT' ⟨B⟩).elim⟩
  let c := z + (r / 2) • v
  have hD₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt := Real.one_le_sqrt.mpr hD₁
  have hsqrt₀ : 0 < Real.sqrt (d : ℝ) := zero_lt_one.trans_le hsqrt
  have hC : eBall c (r / (8 * Real.sqrt d)) ⊆ eBall z r := by
    intro x hx
    have hx' : vecEuclideanNorm (x - c) < r / (8 * Real.sqrt (d : ℝ)) := hx
    have hc : vecEuclideanNorm (c - z) = r / 2 := by
      simp only [c, add_sub_cancel_left, vecEuclideanNorm_smul, hv, mul_one, abs_of_pos (half_pos hr)]
    have h := norm_sub_le_path x c z
    rw [hc] at h
    have hρ : r / (8 * Real.sqrt (d : ℝ)) ≤ r / 8 :=
      div_le_div_of_nonneg_left hr.le (by norm_num) (le_mul_of_one_le_right (by norm_num) hsqrt)
    change vecEuclideanNorm (x - z) < r
    linarith only [hx', h, hρ, hr]
  refine ⟨c, hC, fun B hB hb => ?_⟩
  by_cases hm : (closure B.ball ∩ eBall z r).Nonempty
  · let i : T := ⟨⟨B, hB⟩, hm, hb⟩
    have hN := (hpos B hB).trans_le (hout B hB)
    have hdv := hdot i
    have hn : vecEuclideanNorm (z - B.center) * ((85 / 100 : ℝ) / Real.sqrt d) ≤
        vecDot (z - B.center) v := by
      exact (mul_le_mul_of_nonneg_left hdv hN.le).trans_eq
        (by
          change vecEuclideanNorm (z - B.center) * vecDot (radialDir B.center z) v = _
          rw [vecDot_comm (radialDir B.center z) v, vecDot_comm (z - B.center) v]
          exact Foundations.vecEuclideanNorm_mul_vecDot_radialDir B.center z v)
    have hp : (r / (8 * Real.sqrt (d : ℝ))) * vecEuclideanNorm (z - B.center) <
        (r / 2) * vecDot (z - B.center) v := by
      have hlt : r / (8 * Real.sqrt (d : ℝ)) < r / 2 * ((85 / 100 : ℝ) / Real.sqrt d) := by
        rw [← div_div, show r / 2 * ((85 / 100 : ℝ) / Real.sqrt d) =
          (r / 2 * (85 / 100)) / Real.sqrt d by ring]
        exact div_lt_div_of_pos_right (by linarith only [hr]) hsqrt₀
      calc
        _ < (r / 2 * ((85 / 100 : ℝ) / Real.sqrt d)) * vecEuclideanNorm (z - B.center) :=
          mul_lt_mul_of_pos_right hlt hN
        _ = (r / 2) * (vecEuclideanNorm (z - B.center) * ((85 / 100 : ℝ) / Real.sqrt d)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hn (half_pos hr).le
    apply Disjoint.closure_right _ (isOpen_eBall _ _)
    exact Set.disjoint_left.mpr fun x hx hxB =>
      not_mem_eBall_of_outward_shift (hpos B hB) (hout B hB) hp hx hxB
  · exact (Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm)).symm.mono_left hC

end IsotropicDrift.Construction

end
