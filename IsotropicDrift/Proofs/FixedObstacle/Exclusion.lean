/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
public import Mathlib.Topology.LocallyFinite
import IsotropicDrift.Proofs.FixedObstacle.Arc
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Foundations.GeomGram.Solve
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Exclusion of extra higher spheres at an attachment

A curve on the parent spheres enters the extra ball. Its first contact
with the union of the extra balls would qualify a larger parent set (Section 7 of an earlier version).
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem exists_frontier_of_crossing {C U : Set (Vec d)} (hC : IsPreconnected C)
    (hU : IsOpen U) (hin : (C ∩ U).Nonempty) (hout : (C \ U).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra! hnone
  have hcover : C ⊆ U ∪ (closure U)ᶜ := by
    intro p hp
    by_cases hpu : p ∈ U
    · exact Or.inl hpu
    · refine Or.inr fun hcl => ?_
      have hp' : p ∈ C ∩ frontier U :=
        ⟨hp, by rw [frontier, hU.interior_eq]; exact ⟨hcl, hpu⟩⟩
      exact (hnone ▸ hp' : p ∈ (∅ : Set (Vec d))).elim
  rcases hC.subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover with hs | hs
  · obtain ⟨p, hp, hpu⟩ := hout
    exact hpu (hs hp)
  · obtain ⟨p, hp, hpu⟩ := hin
    exact hs hp (subset_closure hpu)

private theorem arc_search_budget {m : ℕ} (hm : 0 < m) (s : ℝ) (hs : 0 < s) :
    12 ^ m * s + (16 / 5) * ((12 ^ m + 3) * s) < 12 ^ (m + 1) * s := by
  have h : (12 : ℝ) ≤ (12 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hm
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right h hs.le, hs]

private theorem arc_norm_lt {v w : Vec d} (hv : vecEuclideanNorm v = 1)
    {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc 0 (31 * R / 10))
    (hsmall : (31 * R / 10) ^ 2 * vecEuclideanNorm w ≤ R / 1000) :
    vecEuclideanNorm (commonSphereArc v w t) < 16 / 5 * R := by
  let y := commonSphereArc v w t
  have h := vecEuclideanNorm_add_le (t • v) (y - t • v)
  rw [add_sub_cancel, vecEuclideanNorm_smul, abs_of_nonneg ht.1, hv, mul_one] at h
  have he := norm_commonSphereArc_sub_tangent_le v w t
  have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (vecEuclideanNorm_nonneg w)
  change vecEuclideanNorm y ≤ _ at h
  linarith only [h, he, hf, hsmall, ht.2, hR]

theorem disjoint_extra_spheres {higher : Set (LBall d)} {c : LBall d} {Q : Retained d}
    (hρ : 0 < c.radius) (hpos : ∀ B ∈ higher, 0 < B.radius)
    (hloc : LocallyFinite fun B : higher => B.val.ball)
    (hJ : Q.parents.Nonempty) (hsub : (↑Q.parents : Set (LBall d)) ⊆ higher)
    (hp : Q.ball.center ∈ sphereStratum (ballsUnion higher) Q.parents)
    (hclose : vecEuclideanNorm (Q.ball.center - c.center) < 12 ^ Q.parents.card * c.radius)
    (hmax : ∀ J, IsAdmissibleStratum higher c.center c.radius J → J.card ≤ Q.parents.card)
    (hR : Q.ball.radius = (12 ^ Q.parents.card + 3) * c.radius)
    {g : ℝ} (hg : 0 < g) (hgsmall : 1000000 * ((d : ℝ) + 1) * g ≤ 1)
    (hm : Q.parents.card ≤ d)
    (hscale : ∀ B ∈ higher, Q.ball.radius ≤ g * B.radius)
    (hpair : Pairwise fun i j : Q.parents =>
      |vecDot (radialDir i.val.center Q.ball.center) (radialDir j.val.center Q.ball.center)| ≤ 5 * g)
    (hangle : ∀ B ∈ higher, B ∉ Q.parents → ∀ q ∈ frontier B.ball,
      vecEuclideanNorm (q - Q.ball.center) < 3 * Q.ball.radius →
      ∀ j : Q.parents, |vecDot (radialDir j.val.center Q.ball.center) (radialDir B.center q)| ≤ 5 * g) :
    ∀ B ∈ higher, B ∉ Q.parents →
      Disjoint (frontier B.ball) (eBall Q.ball.center (3 * Q.ball.radius)) := by
  classical
  let R := Q.ball.radius
  let p := Q.ball.center
  let J := Q.parents
  let N (i : J) := radialDir i.val.center p
  have hRpos : 0 < R := by
    change 0 < Q.ball.radius
    rw [hR]
    positivity
  have hpr (i : J) : vecEuclideanNorm (p - i.val.center) = i.val.radius :=
    norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 i i.property)
  have hu (i : J) : vecEuclideanNorm (N i) = 1 :=
    norm_radialDir_of_norm_eq (hpos i (hsub i.property)) (hpr i)
  have hm' : (Fintype.card J : ℝ) ≤ d := by exact_mod_cast (by simpa [J] using hm)
  have hdg : (d : ℝ) * g ≤ 1 / 1000000 := by linarith only [hgsmall, hg]
  have hg' : g ≤ 1 / 1000000 := by
    have h := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hg.le
    linarith only [hgsmall, h]
  have hdiag : ((Fintype.card J : ℝ) - 1) * (5 * g) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hm' hg.le
    linarith only [h, hdg, hg]
  have hδ : 2 * (Fintype.card J : ℝ) * (5 * g) ^ 2 ≤ 1 / 100 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hg.le) hg.le
    have hh := mul_le_mul_of_nonneg_right hdg hg.le
    nlinarith only [h, hh, hg']
  intro B hB hBJ
  apply Set.disjoint_left.mpr
  intro q hq hqwindow
  have hdq : vecEuclideanNorm (q - p) < 3 * R := hqwindow
  have hqR := norm_sub_eq_radius_of_mem_frontier hq
  have hdot := hangle B hB hBJ q hq hdq
  obtain ⟨v, hv, htan, hvn⟩ := exists_unit_tangent_of_small_dots N hu hpair hdiag
    (radialDir B.center q) (norm_radialDir_of_norm_eq (hpos B hB) hqR) hdot hδ
  have hlt : J.card < d := by
    have hLI := linearIndependent_of_abs_dot_small N hu (by positivity) hpair
      (hdiag.trans_lt (by norm_num))
    have hvne : v ≠ 0 := by
      intro he
      rw [he, vecEuclideanNorm_zero_vec] at hv
      norm_num at hv
    simpa using card_lt_of_linearIndependent_of_orthogonal hLI hvne htan
  have hrecip (j : J) : |j.val.radius⁻¹| ≤ g / R := by
    have hb := hpos j (hsub j.property)
    rw [abs_of_pos (inv_pos.mpr hb), le_div_iff₀ hRpos, inv_mul_eq_div, div_le_iff₀ hb]
    exact hscale j (hsub j.property)
  obtain ⟨w, hw, hwN, hwbound⟩ := exists_mem_span_dot_eq_of_diagonal_dominance N hu hpair hdiag
    (fun j => j.val.radius⁻¹) hrecip
  have hvw : vecDot v w = 0 := (vecDot_comm v w).trans (vecDot_eq_zero_of_mem_span htan hw)
  let T := 31 * R / 10
  have hT : 0 < T := by unfold T; positivity
  have hwsmall : T ^ 2 * vecEuclideanNorm w ≤ R / 1000 := by
    refine (mul_le_mul_of_nonneg_left hwbound (sq_nonneg T)).trans ?_
    have h := mul_le_mul_of_nonneg_right hm' hg.le
    have hb : (Fintype.card J : ℝ) * g ≤ 1 / 1000000 := h.trans hdg
    have he : T ^ 2 * (2 * (Fintype.card J : ℝ) * (g / R)) =
        (961 / 50) * ((Fintype.card J : ℝ) * g) * R := by
      unfold T
      field_simp [hRpos.ne']
      ring
    rw [he]
    rw [div_eq_inv_mul R]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hRpos.le
  have hwT : T * vecEuclideanNorm w ≤ 1 := by
    apply le_of_mul_le_mul_left _ hT
    have h : R / 1000 ≤ T := by unfold T; linarith only [hRpos]
    nlinarith only [hwsmall, h]
  have harc (r : ℝ) (hr : r ∈ Icc 0 T) : r ^ 2 * vecNormSq w ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hr.2 (vecEuclideanNorm_nonneg w)
    rw [← vecEuclideanNorm_sq, ← mul_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (mul_nonneg hr.1 (vecEuclideanNorm_nonneg w)) (h.trans hwT) _
  let f (r : ℝ) := p + commonSphereArc v w r
  have hf : Continuous f := by
    unfold f commonSphereArc
    have hc : Continuous (fun r : ℝ => 1 - r ^ 2 * vecNormSq w) := by fun_prop
    have hden : Continuous (fun r : ℝ => 1 + Real.sqrt (1 - r ^ 2 * vecNormSq w)) :=
      continuous_const.add (Real.continuous_sqrt.comp hc)
    refine continuous_const.add ((continuous_id.smul continuous_const).sub
      ((continuous_id.pow 2).div hden (fun r => ?_) |>.smul continuous_const))
    exact ne_of_gt (by linarith only [Real.sqrt_nonneg (1 - r ^ 2 * vecNormSq w)])
  let C := f '' Icc 0 T
  let extra := higher \ (↑J : Set (LBall d))
  have hf0 : f 0 = p := by simp [f, commonSphereArc]
  have hbig : 1000 * R ≤ B.radius := by
    have h := mul_le_mul_of_nonneg_right (show 1000 * g ≤ 1 by linarith only [hg'])
      (hpos B hB).le
    have h' := mul_le_mul_of_nonneg_left (hscale B hB) (by norm_num : (0 : ℝ) ≤ 1000)
    linarith only [h, h']
  have hpend : f T ∈ B.ball :=
    commonSphereArc_end_mem_other_ball B (hpos B hB) hqR hv hRpos
      (by rw [vecEuclideanNorm_sub_comm p]; exact hdq.le) hvn hbig hwsmall
  have hpout : p ∉ ballsUnion higher := by
    have hp' := hp.1
    rw [frontier, (isOpen_ballsUnion higher).interior_eq] at hp'
    exact hp'.2
  have hCout : (C \ ballsUnion extra).Nonempty :=
    ⟨p, ⟨0, ⟨le_rfl, hT.le⟩, hf0⟩, fun h => hpout (by
      obtain ⟨D, hD, hDp⟩ := mem_ballsUnion.mp h
      exact mem_ballsUnion.mpr ⟨D, hD.1, hDp⟩)⟩
  have hCin : (C ∩ ballsUnion extra).Nonempty :=
    ⟨f T, ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩, mem_ballsUnion.mpr ⟨B, ⟨hB, hBJ⟩, hpend⟩⟩
  have hCe : IsPreconnected C := (convex_Icc 0 T).isPreconnected.image f hf.continuousOn
  obtain ⟨x, hxC, hxf⟩ := exists_frontier_of_crossing hCe (isOpen_ballsUnion extra) hCin hCout
  have hloc' : LocallyFinite fun D : extra => D.val.ball :=
    hloc.comp_injective (g := fun D : extra => (⟨D.val, D.property.1⟩ : higher))
      (fun _ _ he => Subtype.ext (congrArg (fun D : higher => D.val) he))
  obtain ⟨D, hD, hxD⟩ := exists_ball_of_mem_frontier hloc' hxf
  obtain ⟨r, hr, rfl⟩ := hxC
  have hparent (i : J) : f r ∈ frontier i.val.ball :=
    (mem_ball_frontier_iff (hpos i (hsub i.property))).mpr
      (add_commonSphereArc_mem_spheres Subtype.val (fun j : J => hpos j (hsub j.property))
        hpr hv hvw htan hwN r (harc r hr) i)
  have hxout : f r ∉ ballsUnion higher := by
    intro hx
    obtain ⟨E, hE, hEx⟩ := mem_ballsUnion.mp hx
    by_cases hEJ : E ∈ J
    · have hEf := hparent ⟨E, hEJ⟩
      have hEop : IsOpen E.ball := isOpen_eBall _ _
      rw [frontier, hEop.interior_eq] at hEf
      exact hEf.2 hEx
    · rw [frontier, (isOpen_ballsUnion extra).interior_eq] at hxf
      exact hxf.2 (mem_ballsUnion.mpr ⟨E, ⟨hE, hEJ⟩, hEx⟩)
  have hcard : (insert D J).card = J.card + 1 := Finset.card_insert_of_notMem hD.2
  have hfNorm : vecEuclideanNorm (f r - p) < 16 / 5 * R := by
    change vecEuclideanNorm (p + commonSphereArc v w r - p) < _
    rw [add_sub_cancel_left]
    exact arc_norm_lt hv hRpos hr hwsmall
  have hqual : IsAdmissibleStratum higher c.center c.radius (insert D J) := by
    refine ⟨by omega, ?_, f r, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_insert.mp hE with h | h
      · exact h ▸ hD.1
      · exact hsub h
    · refine ⟨mem_frontier_of_mem_frontier_ball hD.1 hxD hxout, mem_iInter₂.mpr ?_⟩
      intro E hE
      rcases Finset.mem_insert.mp hE with h | h
      · exact h ▸ hxD
      · exact hparent ⟨E, h⟩
    · rw [hcard]
      have hbudget := arc_search_budget (Finset.card_pos.mpr hJ) c.radius hρ
      calc
        _ ≤ vecEuclideanNorm (f r - p) + vecEuclideanNorm (p - c.center) :=
          norm_sub_le_path (f r) p c.center
        _ < (16 / 5) * R + 12 ^ J.card * c.radius := add_lt_add hfNorm hclose
        _ < _ := by simpa only [R, J, hR, add_comm] using hbudget
  have hcontra : (insert D J).card ≤ J.card := hmax _ hqual
  omega

end IsotropicDrift.Construction
