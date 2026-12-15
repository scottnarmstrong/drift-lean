/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.CommonPlane
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Exclusion
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Nearest
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Foundations.GeomGram.Solve
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Uniqueness from the local common sphere

No extra higher sphere meets the triple window. Thus every qualifying
parent lies among the chosen parents, and nearest points can be compared
using the full common sphere inside that window (Section 7).
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem mem_frontier_outside {U : Set (Vec d)} (hU : IsOpen U) {p : Vec d}
    (hp : p ∈ frontier U) : p ∉ U := by
  rw [frontier, hU.interior_eq] at hp
  exact hp.2

theorem disjoint_ball_of_disjoint_frontier {B : LBall d} {p : Vec d} {r : ℝ}
    (hr : 0 < r) (hp : p ∉ B.ball)
    (hdis : Disjoint (frontier B.ball) (eBall p r)) :
    Disjoint B.ball (eBall p r) := by
  have hball : IsOpen B.ball := isOpen_eBall _ _
  have hc : IsPreconnected (eBall p r) := by
    have hEq : eBall p r = PDE.euclideanBall p r :=
      Set.ext fun _ => (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
    rw [hEq]
    exact (PDE.convex_euclideanBall p r).isPreconnected
  by_contra h
  obtain ⟨x, hx, hxB⟩ := not_disjoint_iff_nonempty_inter.mp (disjoint_comm.not.mp h)
  have hpW : p ∈ eBall p r := by
    change vecEuclideanNorm (p - p) < r
    rw [sub_self, vecEuclideanNorm_zero_vec]
    exact hr
  obtain ⟨z, hz, hzB⟩ := exists_frontier_of_crossing hc hball ⟨x, hx, hxB⟩ ⟨p, hpW, hp⟩
  exact Set.disjoint_left.mp hdis hzB hz

theorem local_parents_union {higher : Set (LBall d)} {Q : Retained d}
    (hR : 0 < Q.ball.radius)
    (hp : Q.ball.center ∈ frontier (ballsUnion higher))
    (hpar : (↑Q.parents : Set (LBall d)) ⊆ higher)
    (hex : ∀ B ∈ higher, B ∉ Q.parents →
      Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius))) :
    eBall Q.ball.center (3 * Q.ball.radius) ∩ ballsUnion higher =
      eBall Q.ball.center (3 * Q.ball.radius) ∩ ballsUnion (↑Q.parents : Set (LBall d)) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxU⟩
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hxU
    have hBJ : B ∈ Q.parents := by
      by_contra hbad
      have hb := disjoint_ball_of_disjoint_frontier (mul_pos (by norm_num) hR)
        (fun hpB => mem_frontier_outside (isOpen_ballsUnion higher) hp
          (mem_ballsUnion.mpr ⟨B, hB, hpB⟩)) (hex B hB hbad)
      exact Set.disjoint_left.mp hb hxB hx
    exact ⟨hx, mem_ballsUnion.mpr ⟨B, hBJ, hxB⟩⟩
  · rintro x ⟨hx, hxU⟩
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hxU
    exact ⟨hx, mem_ballsUnion.mpr ⟨B, hpar hB, hxB⟩⟩

private theorem stratum_in_triple_window {higher : Set (LBall d)} {Q : Retained d}
    (hR : 0 < Q.ball.radius) (hpar : (↑Q.parents : Set (LBall d)) ⊆ higher)
    (hpos : ∀ B ∈ higher, 0 < B.radius) (hJ : Q.parents.Nonempty)
    (hp : Q.ball.center ∈ sphereStratum (ballsUnion higher) Q.parents)
    (hex : ∀ B ∈ higher, B ∉ Q.parents →
      Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius)))
    {q : Vec d} (hq : q ∈ eBall Q.ball.center (3 * Q.ball.radius))
    (hinc : ∀ i : Q.parents, vecEuclideanNorm (q - i.val.center) = i.val.radius) :
    q ∈ sphereStratum (ballsUnion higher) Q.parents := by
  have hfront : ∀ B ∈ Q.parents, q ∈ frontier B.ball := fun B hB =>
    (mem_ball_frontier_iff (hpos B (hpar hB))).mpr (hinc ⟨B, hB⟩)
  have hout : q ∉ ballsUnion higher := by
    intro hqU
    have hin := local_parents_union hR hp.1 hpar hex ▸
      (show q ∈ eBall Q.ball.center (3 * Q.ball.radius) ∩ ballsUnion higher from ⟨hq, hqU⟩)
    obtain ⟨B, hB, hqB⟩ := mem_ballsUnion.mp hin.2
    have hBop : IsOpen B.ball := isOpen_eBall _ _
    exact mem_frontier_outside hBop (hfront B hB) hqB
  obtain ⟨B, hB⟩ := hJ
  exact ⟨mem_frontier_of_mem_frontier_ball (hpar hB) (hfront B hB) hout,
    mem_iInter₂.mpr hfront⟩

theorem eq_of_close_nearest_in_stratum {higher : Set (LBall d)} {Q : Retained d}
    (hR : 0 < Q.ball.radius) (hpar : (↑Q.parents : Set (LBall d)) ⊆ higher)
    (hpos : ∀ B ∈ higher, 0 < B.radius) (hJ : Q.parents.Nonempty)
    (hp : Q.ball.center ∈ sphereStratum (ballsUnion higher) Q.parents)
    (hex : ∀ B ∈ higher, B ∉ Q.parents →
      Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius)))
    {g : ℝ} (hg : 0 < g) (hgsmall : 1000000 * ((d : ℝ) + 1) * g ≤ 1)
    (hm : Q.parents.card ≤ d)
    (hscale : ∀ B ∈ higher, Q.ball.radius ≤ g * B.radius)
    (hpair : Pairwise fun i j : Q.parents =>
      |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤ 5 * g)
    {q x : Vec d} (hq : q ∈ sphereStratum (ballsUnion higher) Q.parents)
    (hnear : vecEuclideanNorm (Q.ball.center - x) < Q.ball.radius)
    (hmin : ∀ y ∈ sphereStratum (ballsUnion higher) Q.parents,
      vecEuclideanNorm (Q.ball.center - x) ≤ vecEuclideanNorm (y - x))
    (htie : vecEuclideanNorm (Q.ball.center - x) = vecEuclideanNorm (q - x)) :
    Q.ball.center = q := by
  classical
  let J := Q.parents
  let p := Q.ball.center
  let N (i : J) := radialDir i.val.center p
  have hpr (i : J) : vecEuclideanNorm (p - i.val.center) = i.val.radius :=
    norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 i i.property)
  have hqr (i : J) : vecEuclideanNorm (q - i.val.center) = i.val.radius :=
    norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hq.2 i i.property)
  have hu (i : J) : vecEuclideanNorm (N i) = 1 :=
    norm_radialDir_of_norm_eq (hpos i (hpar i.property)) (hpr i)
  have hm' : (Fintype.card J : ℝ) ≤ d := by exact_mod_cast (by simpa [J] using hm)
  have hdg : (Fintype.card J : ℝ) * g ≤ 1 / 1000000 := by
    have h := mul_le_mul_of_nonneg_right hm' hg.le
    linarith only [h, hgsmall, hg]
  have hdiag : ((Fintype.card J : ℝ) - 1) * (5 * g) ≤ 1 / 2 := by
    linarith only [hdg, hg]
  have hrecip (j : J) : |j.val.radius⁻¹| ≤ g / Q.ball.radius := by
    have hb := hpos j (hpar j.property)
    rw [abs_of_pos (inv_pos.mpr hb), le_div_iff₀ hR, inv_mul_eq_div, div_le_iff₀ hb]
    exact hscale j (hpar j.property)
  obtain ⟨w, hw, hwN, hwbound⟩ := exists_mem_span_dot_eq_of_diagonal_dominance N hu hpair hdiag
    (fun j => j.val.radius⁻¹) hrecip
  have hw0 : w ≠ 0 := by
    obtain ⟨B, hB⟩ := hJ
    have h := hwN ⟨B, hB⟩
    intro hwz
    rw [hwz, vecDot_eq_dotProduct, dotProduct_zero] at h
    exact (inv_pos.mpr (hpos B (hpar hB))).ne' h.symm
  have hwpos := vecEuclideanNorm_pos_iff.mpr hw0
  have hwsmall : Q.ball.radius * vecEuclideanNorm w ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hwbound hR.le).trans ?_
    rw [show Q.ball.radius * (2 * (Fintype.card J : ℝ) * (g / Q.ball.radius)) =
      2 * ((Fintype.card J : ℝ) * g) by field_simp [hR.ne']]
    linarith only [hdg]
  have hrad : Q.ball.radius ≤ (vecEuclideanNorm w)⁻¹ :=
    by simpa only [one_div] using (le_div_iff₀ hwpos).mpr hwsmall
  have hSphere (z : Vec d) := common_spheres_iff_sphere_in_plane (z := z)
    (fun i : J => i.val) (fun i => hpos i (hpar i.property)) hpr hwN hw hw0
  have hp' := (hSphere p).mp hpr
  have hq' := (hSphere q).mp hqr
  by_contra hpq
  have htie' : vecEuclideanNorm (x - p) = vecEuclideanNorm (x - q) := by
    rw [vecEuclideanNorm_sub_comm x p, vecEuclideanNorm_sub_comm x q]
    exact htie
  have hn' : vecEuclideanNorm (x - p) < (vecEuclideanNorm w)⁻¹ :=
    (vecEuclideanNorm_sub_comm x p ▸ hnear).trans_le hrad
  obtain ⟨z, hz, hzV, hzdist, hzclose⟩ := exists_closer_sphere_point_of_tie _
    (inv_pos.mpr hwpos) _ hp'.1 hq'.1 hp'.2 hq'.2 hpq htie' hn'
  have hqp : vecEuclideanNorm (p - q) < 3 * Q.ball.radius := by
    have h := norm_sub_le_path p x q
    rw [← htie', vecEuclideanNorm_sub_comm x p] at h
    linarith only [h, hnear, hR]
  have hzS := stratum_in_triple_window hR hpar hpos hJ hp hex
    (show z ∈ eBall p (3 * Q.ball.radius) from hzdist.trans_lt hqp) ((hSphere z).mpr ⟨hz, hzV⟩)
  rw [vecEuclideanNorm_sub_comm x z, vecEuclideanNorm_sub_comm x p] at hzclose
  exact hzclose.not_ge (hmin z hzS)

end IsotropicDrift.Construction
