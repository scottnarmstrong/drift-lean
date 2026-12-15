/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Geometry
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The lift annuli are not covered by the obstacle

The claim `|A_j ∖ K| > 0` of Section 11, from l.hierarchy(c) with `θ = 3.06 C_rad` on the
root labels of the holes that meet a ball of radius `R_j / 100` in `A_j`. It shows that the
number `d̄_j` is a mean over a set of positive measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

private theorem patch_admissible_mono {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H H' : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (h : H' ⊆ H) : IsAdmissibleHierarchy S n H' := by
  refine ⟨⟨fun β hβ => hH.1.1 β (h hβ), fun T hT => ?_⟩,
    fun β hβ β' hβ' => hH.2.1 β (h hβ) β' (h hβ'), fun β hβ => hH.2.2.1 β (h hβ),
    fun k y => ?_⟩
  · exact (hH.1.2 T hT).subset fun β hβ => ⟨h hβ.1, hβ.2⟩
  · refine (Set.encard_le_encard ?_).trans (hH.2.2.2 k y)
    exact fun β hβ => ⟨h hβ.1, hβ.2⟩

/-- **`|A_j ∖ K| > 0`** (Section 11). -/
theorem patch_clearA_sdiff_volume_pos (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D : Hole d,
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          PatchGeometry p n H D → ∀ j ∈ insert D (patchNeighbors p H D),
            0 < volume (clearA j.rootCenter j.rootRadius \
              obstacleSet (holeBalls p H)) := by
  have hsmall : ForHierarchyScales d fun _ _ S => gHole S ≤ 1 / 500 := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    obtain ⟨N, hN⟩ := enlargement_gHole_threshold (d := d) (K := K) hα
      (show (0 : ℝ) < 1 / 500 by norm_num)
    exact ⟨N, hN⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hierarchy_half_volume hd)
    (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd) hsmall)))
  intro K α S ⟨hHalf, hRoots, hNear, hg⟩ E η Lam n H hH D p g j hj
  have hjH := g.hole j hj
  have hR := g.radius_pos j hjH
  have hd0 : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd0⟩
  let y : Vec d := j.rootCenter + (1.35 * j.rootRadius) • basisVec i₀
  let s : ℝ := j.rootRadius / 100
  have hs : 0 < s := div_pos hR (by norm_num)
  have hy : vecEuclideanNorm (y - j.rootCenter) = 1.35 * j.rootRadius := by
    rw [show y - j.rootCenter = (1.35 * j.rootRadius) • basisVec i₀ from
      add_sub_cancel_left _ _, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec,
      abs_of_pos (mul_pos (by norm_num) hR), mul_one]
  -- the ball lies in the annulus
  have hball : eBall y s ⊆ clearA j.rootCenter j.rootRadius := by
    intro x hx
    change vecEuclideanNorm (x - y) < j.rootRadius / 100 at hx
    have h1 := euclidean_dist_triangle x y j.rootCenter
    have h2 := euclidean_dist_triangle y x j.rootCenter
    have hsymm : vecEuclideanNorm (y - x) = vecEuclideanNorm (x - y) := by
      rw [← neg_sub, vecEuclideanNorm_neg]
    rw [hsymm] at h2
    change 1.10 * j.rootRadius < vecEuclideanNorm (x - j.rootCenter) ∧
      vecEuclideanNorm (x - j.rootCenter) < 1.60 * j.rootRadius
    exact ⟨by linarith only [h2, hy, hx, hR], by linarith only [h1, hy, hx, hR]⟩
  -- the root labels of the holes meeting the ball
  let H' : Set (Label d) := {β ∈ H | ∃ D' ∈ holeSet H, (D'.carrier ∩ eBall y s).Nonempty ∧
    D'.rootCenter = β.center ∧ D'.rootRadius = 3 * (cRad d * β.radius)}
  have hH' : IsAdmissibleHierarchy S n H' := patch_admissible_mono hH fun β hβ => hβ.1
  have hrad : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hAttach : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hθ1 : 1 ≤ 3.06 * cRad d := by linarith only [hrad]
  have hθ2 : 3.06 * cRad d ≤ 6 * cRad d * cAttach d := by
    have h : (3.06 : ℝ) ≤ 6 * cAttach d := by linarith only [hrad, hAttach]
    have := mul_le_mul_of_nonneg_right h (zero_le_one.trans hrad)
    linarith only [this]
  -- a hole meeting the ball is small
  have hmeet : ∀ D' ∈ holeSet H, (D'.carrier ∩ eBall y s).Nonempty →
      D'.rootRadius ≤ j.rootRadius / 500 := by
    rintro D' hD' ⟨x, hxD, hxs⟩
    have hxA := hball hxs
    have hne : D' ≠ j := by
      intro h
      have hx101 := (hRoots n H hH j hjH).2.2.2 (h ▸ hxD)
      change vecEuclideanNorm (x - j.rootCenter) < 1.01 * j.rootRadius at hx101
      linarith only [hx101, hxA.1, hR]
    have hx22 : x ∈ eBall j.rootCenter (2.2 * j.rootRadius) :=
      lt_trans hxA.2 (mul_lt_mul_of_pos_right (by norm_num) hR)
    have h := (hNear n H hH j hjH D' hD' hne ⟨x, hxD, hx22⟩).2
    exact h.trans ((mul_le_mul_of_nonneg_right hg hR.le).trans_eq (by ring))
  have hsize : ∀ β ∈ H', (eBall β.center (3.06 * cRad d * β.radius) ∩ eBall y s).Nonempty →
      3.06 * cRad d * β.radius ≤ s / 4 := by
    rintro β ⟨_, D', hD', hm, _, hr⟩ _
    have h := hmeet D' hD' hm
    rw [hr] at h
    change _ ≤ j.rootRadius / 100 / 4
    linarith only [h, hR]
  have hvol := hHalf n H' hH' y s hs (3.06 * cRad d) hθ1 hθ2 hsize
  have hpos : 0 < volume (eBall y s) :=
    (eBall_isOpen y s).measure_pos _ ⟨y, eBall_center_mem hs⟩
  have hhalf : 0 < volume (eBall y s \ ballUnion (3.06 * cRad d) H') :=
    lt_of_lt_of_le (ENNReal.half_pos hpos.ne') hvol
  -- off the enlarged root balls the ball is off `K`
  refine lt_of_lt_of_le hhalf (measure_mono_ae ?_)
  filter_upwards [g.null] with x hx hxm
  have hxs : x ∈ eBall y s := hxm.1
  refine ⟨hball hxs, fun hK => hxm.2 ?_⟩
  have hxh : x ∈ ⋃ D' ∈ holes p H, D'.carrier := by
    rw [g.carrier_balls]
    exact hx hK
  obtain ⟨D', hD', hxD⟩ := mem_iUnion₂.mp hxh
  obtain ⟨⟨β, hβ, hc, hr, _⟩, _, _, hsub⟩ := hRoots n H hH D' hD'
  have hβ' : β ∈ H' := ⟨hβ, D', hD', ⟨x, hxD, hxs⟩, hc, hr⟩
  refine mem_iUnion₂_of_mem hβ' ?_
  have h := hsub hxD
  rw [hc, hr] at h
  refine eBall_mono_radius _ ?_ h
  have hb := mul_pos (cRad_pos d) (hH.1.1 β hβ).1
  linarith only [hb]

end IsotropicDrift.Foundations.PatchBounds
