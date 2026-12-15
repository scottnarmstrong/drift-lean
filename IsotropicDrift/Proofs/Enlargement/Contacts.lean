/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Foundations.GeomGram.Radial
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-!
# Boundary contacts of a trial

In a single phase, a contact of the smaller generation was tested against the larger one.
Its depth test controls the angle between their normals.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem enlargement_isOpen_eBall (p : Vec d) (r : ℝ) : IsOpen (eBall p r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

private theorem isOpen_ballsUnion (U : Set (LBall d)) : IsOpen (ballsUnion U) :=
  isOpen_iUnion fun B => isOpen_iUnion fun _ => enlargement_isOpen_eBall B.center B.radius

private theorem mem_ballsUnion_of_mem {U : Set (LBall d)} {B : LBall d} {z : Vec d}
    (hB : B ∈ U) (hz : z ∈ B.ball) : z ∈ ballsUnion U :=
  mem_iUnion₂_of_mem hB hz

theorem norm_eq_radius_of_frontier {p z : Vec d} {r : ℝ} (hz : z ∈ frontier (eBall p r)) :
    vecEuclideanNorm (z - p) = r := by
  rw [(enlargement_isOpen_eBall p r).frontier_eq] at hz
  have hcl : closure (eBall p r) ⊆ {x | vecEuclideanNorm (x - p) ≤ r} :=
    closure_minimal (fun _ hx => show _ ≤ r from le_of_lt hx)
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const)
  exact (hcl hz.1).antisymm (le_of_not_gt hz.2)

private theorem norm_sub_le_add (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (x - y) (y - z)

private theorem contact_center_dist {U : Set (LBall d)} {q : Vec d × ℝ}
    {B : LBall d} (hB : B ∈ contactBalls U q) :
    vecEuclideanNorm (B.center - q.1) < B.radius + 10 * Real.sqrt d * q.2 := by
  obtain ⟨z, ⟨hzB, _⟩, hzq⟩ := hB.2
  have hz := norm_eq_radius_of_frontier hzB
  have ht := norm_sub_le_add B.center z q.1
  rw [vecEuclideanNorm_sub_comm B.center z, hz] at ht
  exact ht.trans_lt (add_lt_add_right (show vecEuclideanNorm (z - q.1) < _ from hzq) _)

theorem contactBalls_finite_of_bounded {U : Set (LBall d)} (q : Vec d × ℝ)
    (hfin : ∀ A : Set (Vec d), Bornology.IsBounded A → {B ∈ U | B.center ∈ A}.Finite)
    {r : ℝ} (hr : ∀ B ∈ U, B.radius ≤ r) : (contactBalls U q).Finite := by
  refine (hfin (Metric.ball q.1 (r + 10 * Real.sqrt d * q.2)) Metric.isBounded_ball).subset ?_
  intro B hB
  refine ⟨hB.1, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt
    ((contact_center_dist hB).trans_le (add_le_add_left (hr B hB.1) _))

theorem contact_center_ne_of_scale {U : Set (LBall d)} {q : Vec d × ℝ}
    (hlarge : ∀ B ∈ contactBalls U q, 10 * Real.sqrt d * q.2 ≤ B.radius)
    {B : LBall d} (hB : B ∈ contactBalls U q) : q.1 ≠ B.center := by
  obtain ⟨z, ⟨hzB, _⟩, zq⟩ := hB.2
  intro heq
  have h := norm_eq_radius_of_frontier hzB
  have hz : vecEuclideanNorm (z - q.1) < 10 * Real.sqrt d * q.2 := zq
  exact (not_lt_of_ge (hlarge B hB)) ((h ▸ (heq ▸ hz : vecEuclideanNorm (z - B.center) < _)))

private theorem dot_unitNormal_ge_of_center_dist {B C : LBall d} {z : Vec d} {θ : ℝ}
    (hB : 0 < B.radius) (hC : 0 < C.radius) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hzB : vecEuclideanNorm (z - B.center) = B.radius)
    (hzC : C.radius ≤ vecEuclideanNorm (z - C.center))
    (hBC : vecEuclideanNorm (B.center - C.center) ≤ C.radius + θ * B.radius) :
    -θ ≤ vecDot (unitNormal B.center z) (unitNormal C.center z) := by
  set t := vecEuclideanNorm (z - C.center) with ht
  have ht0 : 0 < t := hC.trans_le hzC
  have hdist := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hBC 2
  have hall : 2 * vecDot (z - B.center) (z - C.center) =
      B.radius ^ 2 + t ^ 2 - vecEuclideanNorm (B.center - C.center) ^ 2 := by
    have h := vecEuclideanNorm_sub_sq (z - B.center) (z - C.center)
    rw [show (z - B.center) - (z - C.center) = C.center - B.center by abel,
      vecEuclideanNorm_sub_comm C.center B.center, hzB, ← ht] at h
    linarith only [h]
  have hfac : 0 ≤ (1 - θ ^ 2) * B.radius ^ 2 := by
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hθ.1 hθ.2)) (sq_nonneg _)
  have ht2 := pow_le_pow_left₀ hC.le hzC 2
  have hterm := mul_le_mul_of_nonneg_left hzC (mul_nonneg hθ.1 hB.le)
  have hbnd : -(θ * B.radius * t) ≤ vecDot (z - B.center) (z - C.center) := by
    nlinarith only [hall, hdist, hfac, ht2, hterm]
  have hd : vecDot (unitNormal B.center z) (unitNormal C.center z) =
      vecDot (z - B.center) (z - C.center) / (B.radius * t) := by
    rw [unitNormal, unitNormal, hzB, ← ht, vecDot_eq_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, vecDot_eq_dotProduct, div_eq_inv_mul,
      mul_inv, mul_assoc]
  rw [hd, le_div_iff₀ (mul_pos hB ht0)]
  simpa only [neg_mul, mul_assoc] using hbnd

private theorem depth_test_of_contacts {n N j : ℕ} {top prev : Set (LBall d)}
    {q : Vec d × ℝ} {B C : LBall d}
    (htop : ∀ D ∈ top, D.label.generation = N)
    (hB : B ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q)
    (hC : C ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q)
    (hgen : B.label.generation < C.label.generation)
    (hsmall : 2 * (10 * Real.sqrt d * q.2) < 1.5 * B.radius) :
    vecEuclideanNorm (B.center - C.center) ≤ C.radius + varthetaD d * B.radius := by
  let W := rebuildPhase n N top prev
  let U := {D ∈ W | j < D.label.generation}
  let V := {D ∈ W | B.label.generation < D.label.generation}
  have hsub : ballsUnion V ⊆ ballsUnion U := by
    apply iUnion₂_mono'
    exact fun D hD => ⟨D, ⟨hD.1, hB.1.2.trans hD.2⟩, subset_rfl⟩
  have hCgen : C.label.generation ≤ N := by
    have h := hC.1.1
    rw [rebuildPhase_eq _ _ _ _ htop] at h
    rcases h with h | ⟨D, _, hg, hreb⟩
    · exact (htop C h).le
    · exact (hreb.1 ▸ hg).le
  have hRet : IsRetainedTrial V (B.center, B.radius) := by
    have h := hB.1.1
    rw [rebuildPhase_eq _ _ _ _ htop] at h
    rcases h with h | ⟨D, _, _, hre⟩
    · exact (not_lt_of_ge hCgen ((htop B h) ▸ hgen)).elim
    · have heq := hre.2.2.2
      rw [← hre.1] at heq
      exact heq
  have hCV : C ∈ V := ⟨hC.1.1, hgen⟩
  obtain ⟨z, ⟨hzC, hzU⟩, hzq⟩ := hC.2
  have hzcl : z ∈ closure C.ball := hzC.1
  have hzV : z ∈ frontier (ballsUnion V) := by
    rw [(isOpen_ballsUnion V).frontier_eq]
    exact ⟨closure_mono (subset_biUnion_of_mem (u := LBall.ball) hCV) hzcl,
      fun hz => ((isOpen_ballsUnion U).frontier_eq ▸ hzU).2 (hsub hz)⟩
  have hzdist : vecEuclideanNorm (z - B.center) < 2.5 * B.radius := by
    have h1 := norm_sub_le_add z q.1 B.center
    have h2 := contact_center_dist hB
    rw [vecEuclideanNorm_sub_comm q.1 B.center] at h1
    have h3 : vecEuclideanNorm (z - q.1) < 10 * Real.sqrt d * q.2 := hzq
    linarith only [h1, h2, h3, hsmall]
  have hnear : C ∈ nearBalls V (B.center, B.radius) := by
    have hpos := (vecEuclideanNorm_nonneg _).trans_lt hzdist
    have hwindow : vecEuclideanNorm (z - B.center) < 10 * Real.sqrt d * B.radius := by
      have hd : 0 < d := by
        by_contra! hd
        have hd0 : d = 0 := by omega
        subst d
        simp at hzq
        exact (not_lt_of_ge (vecEuclideanNorm_nonneg _)) hzq
      have hs : 1 ≤ Real.sqrt (d : ℝ) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hd)
      have hr : 0 ≤ B.radius := by linarith only [hpos]
      have hm := mul_le_mul_of_nonneg_right hs hr
      rw [mul_assoc]
      linarith only [hzdist, hm, hr]
    refine ⟨⟨hCV, ⟨z, ⟨hzC, hzV⟩, hwindow⟩⟩, ?_⟩
    exact (closure_inter_open_nonempty_iff (enlargement_isOpen_eBall _ _)).mp ⟨z, hzcl, hzdist⟩
  linarith only [hRet.2 C hnear]

private theorem unitNormal_sub_le {a z p : Vec d} (hz : z ≠ a) :
    vecEuclideanNorm (unitNormal a p - unitNormal a z) ≤
      2 * vecEuclideanNorm (p - z) / vecEuclideanNorm (z - a) := by
  have h := vecEuclideanNorm_radialDir_add_sub_le hz (p - z)
  rw [show z + (p - z) = p by abel] at h
  exact h

private theorem dot_unitNormal_transport {a b p z : Vec d} {ε : ℝ}
    (ha : vecEuclideanNorm (unitNormal a p - unitNormal a z) ≤ ε)
    (hb : vecEuclideanNorm (unitNormal b p - unitNormal b z) ≤ ε) :
    vecDot (unitNormal a z) (unitNormal b z) - 2 * ε ≤
      vecDot (unitNormal a p) (unitNormal b p) := by
  have hleft := abs_vecDot_le_vecEuclideanNorm_mul
    (unitNormal a p - unitNormal a z) (unitNormal b p)
  have hright := abs_vecDot_le_vecEuclideanNorm_mul
    (unitNormal a z) (unitNormal b p - unitNormal b z)
  have hL := (neg_abs_le _).trans' (neg_le_neg (hleft.trans
    ((mul_le_of_le_one_right (vecEuclideanNorm_nonneg _)
      (vecEuclideanNorm_radialDir_le_one b p)).trans ha)))
  have hR := (neg_abs_le _).trans' (neg_le_neg (hright.trans
    ((mul_le_of_le_one_left (vecEuclideanNorm_nonneg _)
      (vecEuclideanNorm_radialDir_le_one a z)).trans hb)))
  rw [vecDot_eq_dotProduct, sub_dotProduct, ← vecDot_eq_dotProduct,
    ← vecDot_eq_dotProduct] at hL
  rw [vecDot_eq_dotProduct, dotProduct_sub, ← vecDot_eq_dotProduct,
    ← vecDot_eq_dotProduct] at hR
  linarith only [hL, hR]

private theorem contact_pair_ordered {n N j : ℕ} {top prev : Set (LBall d)}
    {q : Vec d × ℝ} {B C : LBall d}
    (htop : ∀ D ∈ top, D.label.generation = N)
    (hB : B ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q)
    (hC : C ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q)
    (hgen : B.label.generation < C.label.generation)
    (hBr : 0 < B.radius) (hCr : 0 < C.radius)
    (hBscale : 2 * (10 * Real.sqrt d * q.2) ≤ 1 / (12 * ((d : ℝ) + 1)) * B.radius)
    (hCscale : 2 * (10 * Real.sqrt d * q.2) ≤ 1 / (12 * ((d : ℝ) + 1)) * C.radius) :
    -(1 / (2 * ((d : ℝ) + 1))) ≤
      vecDot (unitNormal B.center q.1) (unitNormal C.center q.1) := by
  let ε : ℝ := 1 / (12 * ((d : ℝ) + 1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hεlt : ε < 1.5 := by
    dsimp [ε]
    apply (div_lt_iff₀ (by positivity : 0 < 12 * ((d : ℝ) + 1))).mpr
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith only [hd]
  have hdepth := depth_test_of_contacts htop hB hC hgen
    (hBscale.trans_lt (mul_lt_mul_of_pos_right hεlt hBr))
  obtain ⟨z, ⟨hzB, hzU⟩, hzq⟩ := hB.2
  have hzBr := norm_eq_radius_of_frontier hzB
  have hzCr : C.radius ≤ vecEuclideanNorm (z - C.center) := by
    refine le_of_not_gt fun hz => ?_
    rw [(isOpen_ballsUnion _).frontier_eq] at hzU
    exact hzU.2 (mem_ballsUnion_of_mem hC.1 hz)
  have hθ : varthetaD d ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by unfold varthetaD; positivity, ?_⟩
    unfold varthetaD
    apply (div_le_iff₀ (by positivity : 0 < 3 * ((d : ℝ) + 1))).mpr
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith only [hd]
  have hdot := dot_unitNormal_ge_of_center_dist hBr hCr hθ hzBr hzCr hdepth
  have htransport (A : LBall d) (hAr : 0 < A.radius)
      (hzAr : A.radius ≤ vecEuclideanNorm (z - A.center))
      (hscale : 2 * (10 * Real.sqrt d * q.2) ≤ ε * A.radius) :
      vecEuclideanNorm (unitNormal A.center q.1 - unitNormal A.center z) ≤ ε := by
    have hp := hAr.trans_le hzAr
    have hne : z ≠ A.center := fun he => (vecEuclideanNorm_pos_iff.mp hp) (sub_eq_zero.mpr he)
    refine (unitNormal_sub_le hne).trans ((div_le_iff₀ hp).mpr ?_)
    have hz' : vecEuclideanNorm (q.1 - z) < 10 * Real.sqrt d * q.2 := by
      rw [vecEuclideanNorm_sub_comm]
      exact hzq
    exact (mul_le_mul_of_nonneg_left hz'.le two_pos.le).trans
      (hscale.trans (mul_le_mul_of_nonneg_left hzAr hε))
  have htransported := dot_unitNormal_transport (htransport B hBr hzBr.ge hBscale)
    (htransport C hCr hzCr hCscale)
  have hεθ : -(1 / (2 * ((d : ℝ) + 1))) = -varthetaD d - 2 * ε := by
    unfold varthetaD
    dsimp [ε]
    field_simp
    ring
  rw [hεθ]
  linarith only [hdot, htransported]

theorem contactNormals_pairwise_of_rebuildPhase {n N j : ℕ} {top prev : Set (LBall d)}
    {q : Vec d × ℝ} (htop : ∀ D ∈ top, D.label.generation = N)
    (hscale : ∀ B ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q,
      0 < B.radius ∧ 2 * (10 * Real.sqrt d * q.2) ≤ 1 / (12 * ((d : ℝ) + 1)) * B.radius)
    (hsep : ∀ B C : LBall d,
      B ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q →
      C ∈ contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q →
      B ≠ C → B.label.generation = C.label.generation →
      B.radius + C.radius + 2 * (10 * Real.sqrt d * q.2) ≤
        vecEuclideanNorm (B.center - C.center)) :
    ((fun B : LBall d => unitNormal B.center q.1) ''
      contactBalls {D ∈ rebuildPhase n N top prev | j < D.label.generation} q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v := by
  rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hne
  have hBC : B ≠ C := fun h => hne (congrArg (fun D : LBall d => unitNormal D.center q.1) h)
  obtain ⟨hBr, hBrs⟩ := hscale B hB
  obtain ⟨hCr, hCrs⟩ := hscale C hC
  rcases lt_trichotomy B.label.generation C.label.generation with hlt | heq | hgt
  · exact contact_pair_ordered htop hB hC hlt hBr hCr hBrs hCrs
  · have hfar := hsep B C hB hC hBC heq
    have htri := norm_sub_le_add B.center q.1 C.center
    rw [vecEuclideanNorm_sub_comm q.1 C.center] at htri
    have h₁ := contact_center_dist hB
    have h₂ := contact_center_dist hC
    linarith only [hfar, htri, h₁, h₂]
  · rw [vecDot_comm]
    exact contact_pair_ordered htop hC hB hgt hCr hBr hCrs hBrs

end IsotropicDrift.Construction

end
