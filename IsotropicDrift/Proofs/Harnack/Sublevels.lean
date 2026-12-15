/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harnack.Exterior
import IsotropicDrift.Proofs.Harnack.Exit
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Sublevel bounds for the Harnack quotient cutoff

Stopping at the radii specified in Section 9 and using
the paid-length bound gives the outer inclusions at every physical scale.
-/

public section

open PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem harnack_quotient_radius_bound {n : ℕ} {H : Set (Label d)}
    (hH : IsHierarchy n H) {s r : ℝ} (hrs : r < 2 * s)
    (hsmall : ∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
      β.radius ≤ s / 10 ^ 3)
    (hscale : (10 : ℝ) * (2.10 * (s / 10 ^ 3)) ≤ r) :
    10 * meetingRadius (ballsOfList (harnackQuotientList H)) (closedEBall 0 r) ≤ ENNReal.ofReal r := by
  have hR : meetingRadius (ballsOfList (harnackQuotientList H)) (closedEBall 0 r) ≤
      ENNReal.ofReal (2.10 * (s / 10 ^ 3)) := by
    refine iSup_le fun B => iSup_le fun hB => iSup_le fun hmeet => ?_
    obtain ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ := hB
    have hsub : closedEBall (0 : Vec d) r ⊆ eBall 0 (2 * s) :=
      fun _ hx => (show vecEuclideanNorm (_ - 0) ≤ r from hx).trans_lt hrs
    have hpos : 0 < 2.10 * β.radius := mul_pos (by norm_num) (hH.1 β hβ).1
    have hmeet' : (closure (eBall β.center (2.10 * β.radius)) ∩ eBall 0 (2 * s)).Nonempty := by
      have he : closure (eBall β.center (2.10 * β.radius)) = closedEBall β.center (2.10 * β.radius) :=
        closure_ball_eq_closedEBall (B := ⟨β, β.center, 2.10 * β.radius⟩) hpos
      rw [he]
      exact hmeet.mono (inter_subset_inter_right _ hsub)
    have ho := isOpen_eBall (0 : Vec d) (2 * s)
    have hx := (closure_inter_open_nonempty_iff ho).mp hmeet'
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsmall β hβ hx) (by norm_num))
  refine (mul_le_mul' le_rfl hR).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hscale

private theorem pathIn_closedEBall {r : ℝ} (hr : 0 ≤ r) {P : List (Vec d)}
    (hP : ∀ y ∈ P, y ∈ closedEBall 0 r) : IsPathIn (closedEBall 0 r) P := by
  refine ⟨hP, ?_⟩
  have hc : Convex ℝ (closedEBall (0 : Vec d) r) := by
    have he : closedEBall (0 : Vec d) r = euclideanClosedBall 0 r :=
      Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
    rw [he]
    exact convex_euclideanClosedBall _ _
  intro z hz
  have hzip := List.of_mem_zip (show (z.1, z.2) ∈ P.zip P.tail from hz)
  exact hc.segment_subset (hP z.1 hzip.1) (hP z.2 (List.tail_subset _ hzip.2))

/-- The four sublevel inclusions of Section 9, at physical scale `s`. -/
theorem harnack_quotient_sublevels (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
    ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → eBall (0 : Vec d) (σ * s) ⊆
        {x | harnackQuotient H x < σ * s}) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 →
        {x | harnackQuotient H x < σ * s} ⊆ {x | harnackQuotient H x ≤ 2 / 3 * s}) ∧
      {x | harnackQuotient H x ≤ 2 / 3 * s} ⊆ eBall (0 : Vec d) (0.9 * s) ∧
      {x | harnackQuotient H x ≤ 1.42 * s} ⊆ eBall (0 : Vec d) (1.87 * s) := by
  apply (quotientDist_paid_lower_bound hd).mono
  intro _ _ _ hpaid n H hH s hs hsmall
  have hA : 2.10 ≤ 2 * cRad d * cAttach d := by
    have hcRad' : 2 ≤ cRad d := by
      unfold cRad
      have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [h]
    have h := le_mul_of_one_le_right (cRad_pos d).le (one_le_cAttach d)
    linarith only [hcRad', h, show 2 * cRad d * cAttach d = 2 * (cRad d * cAttach d) by ring]
  have hlower {r : ℝ} (hr : 0 < r) (hrs : r < 2 * s)
      (hscale : 10 * (2.10 * (s / 10 ^ 3)) ≤ r) {x : Vec d} (hx : r ≤ vecEuclideanNorm x) :
      0.76 * r ≤ harnackQuotient H x := by
    apply le_quotientDistBalls_of_sphere hr _ hx
    intro z P hP hW hz
    have hnorm : vecEuclideanNorm (z - 0) = r := by rwa [sub_zero]
    have hclosed : IsClosed (closedEBall (0 : Vec d) r) :=
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    rw [← hnorm]
    apply (hpaid n H hH 2.10 (by norm_num) hA _ (harnackQuotientList_isRescaledList hH.1)
      _ hclosed z 0 P hP (pathIn_closedEBall hr.le hW)).1
    rw [hnorm]
    exact harnack_quotient_radius_bound hH.1 hrs hsmall hscale
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ _ _ x hx
    change harnackQuotient H x < σ * s
    change vecEuclideanNorm (x - 0) < σ * s at hx
    rw [sub_zero] at hx
    exact (harnackQuotient_le_norm H x).trans_lt hx
  · intro σ _ hσ x hx
    exact (show harnackQuotient H x < σ * s from hx).le.trans (mul_le_mul_of_nonneg_right hσ hs.le)
  · intro x hx
    change vecEuclideanNorm (x - 0) < 0.9 * s
    rw [sub_zero]
    by_contra! hh
    have h := hlower (by positivity : 0 < 0.9 * s) (by linarith only [hs]) (by linarith only [hs]) hh
    have hx' : harnackQuotient H x ≤ 2 / 3 * s := hx
    linarith only [h, hx', hs]
  · intro x hx
    change vecEuclideanNorm (x - 0) < 1.87 * s
    rw [sub_zero]
    by_contra! hh
    have h := hlower (by positivity : 0 < 1.87 * s) (by linarith only [hs]) (by linarith only [hs]) hh
    have hx' : harnackQuotient H x ≤ 1.42 * s := hx
    linarith only [h, hx', hs]

end IsotropicDrift.Construction

end
