/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Geometry of the generation-ordered weights

The index set of neighboring holes in Section 11 is finite, and
two cutoffs of the same root generation have disjoint support (Section 11).
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem meets_of_cutoff_balls_overlap {D D' : Hole d}
    (hR' : 0 < D'.rootRadius) (hRle : D'.rootRadius ≤ D.rootRadius)
    (hD' : eBall D'.rootCenter D'.rootRadius ⊆ D'.carrier)
    {x : Vec d} (hx : x ∈ eBall D.rootCenter (1.39 * D.rootRadius))
    (hx' : x ∈ eBall D'.rootCenter (1.39 * D'.rootRadius)) :
    (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty := by
  let y := D'.rootCenter + (0.7 : ℝ) • (x - D'.rootCenter)
  have hy : y - D'.rootCenter = (0.7 : ℝ) • (x - D'.rootCenter) := add_sub_cancel_left _ _
  have hyx : y - x = (-0.3 : ℝ) • (x - D'.rootCenter) := by
    rw [show (-0.3 : ℝ) = 0.7 - 1 by norm_num, sub_smul, one_smul]
    dsimp only [y]
    abel
  change vecEuclideanNorm (x - D.rootCenter) < _ at hx
  change vecEuclideanNorm (x - D'.rootCenter) < _ at hx'
  refine ⟨y, hD' ?_, ?_⟩
  · change vecEuclideanNorm (y - D'.rootCenter) < _
    rw [hy, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7)]
    linarith only [hx', hR']
  · change vecEuclideanNorm (y - D.rootCenter) < _
    have ht := euclidean_dist_triangle y x D.rootCenter
    rw [hyx, vecEuclideanNorm_smul, abs_of_neg (by norm_num : (-0.3 : ℝ) < 0)] at ht
    linarith only [ht, hx, hx', hRle, hR']

/-- The same-generation cutoff supports occurring in Section 11
are disjoint. -/
theorem patch_same_generation_disjoint_support (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D →
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        holeGen p H D' = holeGen p H D →
        Disjoint (tsupport (holeCutoff p H D)) (tsupport (holeCutoff p H D')) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
      (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)))
  intro K α S ⟨hRoots, hSupp, hnear⟩ E η Lam n H hH D hD D' hD' hne p heq
  obtain ⟨⟨β, hβ, _, hR, _⟩, _, hin, _⟩ := hRoots n H hH D hD
  obtain ⟨⟨β', hβ', _, hR', _⟩, _, hin', _⟩ := hRoots n H hH D' hD'
  have hpos : 0 < D.rootRadius := by
    rw [hR]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hpos' : 0 < D'.rootRadius := by
    rw [hR']
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β' hβ').1)
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have hBx := hSupp E η Lam n H hH D hD hx
  have hBx' := hSupp E η Lam n H hH D' hD' hx'
  rcases le_total D'.rootRadius D.rootRadius with h | h
  · have hm := meets_of_cutoff_balls_overlap hpos' h hin' hBx hBx'
    exact (ne_of_lt (hnear n H hH D hD D' hD' hne hm).1) heq
  · have hm := meets_of_cutoff_balls_overlap hpos h hin hBx' hBx
    exact (ne_of_lt (hnear n H hH D' hD' D hD hne.symm hm).1) heq.symm

/-- The other holes meeting `B_{1.4}` in Section 11 form a finite
set, by the radius and center bounds in Section 11. -/
theorem patch_neighbors_finite (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H,
        {D' ∈ holeSet H | D' ≠ D ∧ (D'.carrier ∩
          eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}.Finite := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
      (neighbor_ball_subset_of_meets_patch_ball hd)))
  intro K α S ⟨hRoots, hComp, hnear⟩ n H hH D hD
  let I : Set (Hole d) := {D' ∈ holeSet H | D' ≠ D ∧
    (D'.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}
  change I.Finite
  choose β hβ hc hr _ using fun D' : I => (hRoots n H hH D' D'.property.1).1
  let T := Metric.ball D.rootCenter (1.41 * D.rootRadius)
  have hT := hH.1.2 T Metric.isBounded_ball
  have hp (D' : I) : 0 < D'.val.rootRadius := by
    rw [hr D']
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 _ (hβ D')).1)
  have hm : MapsTo β univ {a ∈ H | a.center ∈ T} := by
    intro D' _
    refine ⟨hβ D', ?_⟩
    rw [← hc D']
    have h := (hnear n H hH D hD D' D'.property.1 D'.property.2.1 D'.property.2.2).2
    have hc' := h (eBall_center_mem (mul_pos (by norm_num) (hp D')))
    change D'.val.rootCenter ∈ Metric.ball D.rootCenter (1.41 * D.rootRadius)
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt
      (show vecEuclideanNorm (D'.val.rootCenter - D.rootCenter) < _ from hc')
  have hi : InjOn β univ := by
    intro D' _ D'' _ he
    have hcenter : D'.val.rootCenter = D''.val.rootCenter :=
      (hc D').trans ((congrArg Label.center he).trans (hc D'').symm)
    have hD' := D'.property.1
    have hD'' := D''.property.1
    have hx' := (hRoots n H hH D' hD').2.2.1 (eBall_center_mem (hp D'))
    have hx'' := (hRoots n H hH D'' hD'').2.2.1 (eBall_center_mem (hp D''))
    rw [← hcenter] at hx''
    apply Subtype.ext
    apply (hComp n H hH).1.2 hD' hD''
    exact (component_eq_at hD'.1 hx').symm.trans (component_eq_at hD''.1 hx'')
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp (Set.Finite.of_injOn hm hi hT))

end IsotropicDrift.Foundations.PatchCore
