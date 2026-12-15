/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.HierarchyFacts
public import IsotropicDrift.Proofs.RecordsBuild.RebuildBalls
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.RecordsBuild.HoleTransfer
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith

/-!
# Rebuilding, holes (`p.records`, Section 13)

A hole of either construction missing `⋃_β B_{3.2 r̂_β}(x_β)`, `β ∈ 𝒩`, is a hole of both, with the
same root and screen; the holes of either construction meeting it lie in `⋃_β B_{3.5 r̂_β}(x_β)`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `⋃_{β ∈ 𝒩} B_{c r̂_β}(x_β)`. -/
@[expose] def newZone (c : ℝ) (Nw : Set (Label d)) : Set (PDE.Vec d) :=
  ⋃ β ∈ Nw, eBall β.center (c * (cRad d * β.radius))

/-- The root radii of the old labels of stage `n`: `3 r̂_β ≤ ρ_n = 3 r_{n-1}^{-2.25τ} r_n`. -/
theorem old_root_radius_le {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {β : Label d} (hβ : β ∈ H) :
    3 * (cRad d * β.radius) ≤ 3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n) := by
  obtain ⟨_, h9, hgen⟩ := hH.1.1 β hβ
  have h1 := (hH.2.2.1 β hβ).2
  have h2 := oldRadius_mono S (show 1 ≤ β.generation by omega) hgen
  linarith only [h1, h2]

/-- Every component of the fixed obstacle of the hole list of an admissible hierarchy has a root. -/
theorem holes_exists_root (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ C ∈ components (ballsUnion (obstacleBalls 2.50 (holeList H))),
        ∃ R, IsRootIn (obstacleBalls 2.50 (holeList H)) C R := by
  refine ForHierarchyScales.mono (fixed_obstacle_attached hd) ?_
  intro K α S hatt n H hH C hC
  obtain ⟨hA1, hA⟩ := holeList_scale_bounds hd
  have := (hatt n H hH _ hA1 hA _ (holeList_isRescaledList hH.1) 2.50 (by norm_num) le_rfl).2.2.1
  exact ((this.2.2.1 C hC).1).exists

/-- The balls of an obstacle of an admissible hierarchy have generation at least `9`. -/
theorem obstacleBall_generation_ge {S : ScaleParameters K α} {m : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S m H) {B : LBall d} (hB : B ∈ obstacleBalls 2.50 (holeList H)) :
    9 ≤ B.label.generation := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff 2.50 (holeList H) m
    (list_generation_le hH (holeList_isRescaledList hH.1)) Q).mp hQ
  obtain ⟨β, hβ, rfl⟩ := hc
  rw [ho.1]
  exact (hH.1.1 β hβ).2.1

/-- The conclusion of the rebuilding for holes at the scales `S`: for the hierarchies `ℋ_n` and
`ℋ_t = ℋ_n ∪ 𝒩`. -/
@[expose] def RebuildHolesBody (S : ScaleParameters K α) : Prop :=
    ∀ (n : ℕ) (H Nw : Set (Label d)), 8 ≤ n →
      IsAdmissibleHierarchy S n H → IsAdmissibleHierarchy S (n + 1) (H ∪ Nw) →
      (∀ β ∈ Nw, β.generation = n + 1) →
      rebuildRadius S n 9 ≤
        1.6 * (2 * 12 ^ d + 3) * (3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n)) →
      (∀ β ∈ Nw, (10 + 1.6 * (2 * 12 ^ d + 3)) *
          (3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n)) ≤ 0.2 * (cRad d * β.radius)) →
      (∀ D, (D ∈ holeSet H ∨ D ∈ holeSet (H ∪ Nw)) → Disjoint D.carrier (newZone 3.2 Nw) →
        D ∈ holeSet H ∧ D ∈ holeSet (H ∪ Nw)) ∧
      (∀ D, (D ∈ holeSet H ∨ D ∈ holeSet (H ∪ Nw)) → (D.carrier ∩ newZone 3.2 Nw).Nonempty →
        D.carrier ⊆ newZone 3.5 Nw)

/-- **Rebuilding, holes** (Section 13). -/
theorem rebuild_holes (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => RebuildHolesBody S := by
  refine ForHierarchyScales.mono (ForHierarchyScales.and (rebuild_balls hd)
    (ForHierarchyScales.and (hole_roots hd) (holes_exists_root hd))) ?_
  intro K α S ⟨hballs, hroots, hrootex⟩ n H Nw hn hH hG hgen hsum hz
  set ρ := 3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n) with hρdef
  set cd : ℝ := 2 * 12 ^ d + 3 with hcd
  have hcd0 : 0 ≤ cd := by positivity
  have hρ0 : 0 ≤ ρ := by
    have := hierarchy_radius_pos S n
    have := hierarchy_radius_pos S (n - 1)
    positivity
  have hcrad : 0 < cRad d := by unfold cRad; positivity
  have hrhat : ∀ β ∈ Nw, 0 ≤ cRad d * β.radius := fun β hβ => by
    have hb : 0 < β.radius := (hG.1.1 β (Or.inr hβ)).1
    positivity
  set G := H ∪ Nw with hGdef
  have hHG : H ⊆ G := subset_union_left
  have hH1 := isAdmissibleHierarchy_succ hH
  have hcommon : ∀ B ∈ obstacleBalls 2.50 (holeList H) ∪ obstacleBalls 2.50 (holeList G),
      ¬ B.ball ⊆ rebuildZone Nw (rebuildRadius S n 9) →
      B ∈ obstacleBalls 2.50 (holeList H) ∧ B ∈ obstacleBalls 2.50 (holeList G) := by
    intro B hB hnot
    refine hballs n H Nw hH hG hgen 9 (by omega) B hB ?_ hnot
    rcases hB with hB | hB
    · exact obstacleBall_generation_ge hH hB
    · exact obstacleBall_generation_ge hG hB
  -- the holes of a sub-hierarchy through `u ∉ zone` are small
  have hsmall : ∀ (m : ℕ) (H' : Set (Label d)), IsAdmissibleHierarchy S m H' → H' ⊆ G →
      ∀ {u : PDE.Vec d}, u ∉ newZone 3.2 Nw → ∀ D ∈ holeSet H', u ∈ D.carrier →
        10 * D.rootRadius ≤ 10 * ρ ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
    intro m H' hH' hsub u hu D hD huD
    obtain ⟨⟨β, hβ, hcen, hrad, _⟩, _, _, hcar⟩ := hroots m H' hH' D hD
    refine ⟨?_, hcar⟩
    rcases hsub hβ with hβH | hβN
    · have : 3 * (cRad d * β.radius) ≤ ρ := old_root_radius_le hH hβH
      rw [hrad]
      linarith only [this]
    · exfalso
      apply hu
      refine mem_iUnion₂.mpr ⟨β, hβN, ?_⟩
      have h1 : PDE.vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hcar huD
      rw [hcen, hrad] at h1
      change PDE.vecEuclideanNorm (u - β.center) < 3.2 * (cRad d * β.radius)
      linarith only [h1, hrhat β hβN]
  -- the window of `u` misses `X_9`
  have hwin : ∀ u : PDE.Vec d, u ∉ newZone 3.2 Nw →
      eBall u (10 * ρ) ∩ rebuildZone Nw (rebuildRadius S n 9) = ∅ := by
    intro u hu
    refine eq_empty_of_forall_notMem fun w ⟨hwu, hwX⟩ => ?_
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hwX
    apply hu
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have h1 : PDE.vecEuclideanNorm (w - u) < 10 * ρ := hwu
    have h2 : PDE.vecEuclideanNorm (w - β.center) < 3 * (cRad d * β.radius) +
        rebuildRadius S n 9 := hwβ
    have h3 := euclidean_dist_triangle u w β.center
    rw [PDE.vecEuclideanNorm_sub_comm u w] at h3
    have h4 := hz β hβ
    change PDE.vecEuclideanNorm (u - β.center) < 3.2 * (cRad d * β.radius)
    nlinarith only [h1, h2, h3, h4, hsum, hρ0, hcd0]
  have hagree : ∀ u : PDE.Vec d, u ∉ newZone 3.2 Nw →
      ballsMeeting (eBall u (10 * ρ)) (obstacleBalls 2.50 (holeList H)) =
        ballsMeeting (eBall u (10 * ρ)) (obstacleBalls 2.50 (holeList G)) := by
    intro u hu
    have key : ∀ B : LBall d, B ∈ obstacleBalls 2.50 (holeList H) ∪ obstacleBalls 2.50 (holeList G) →
        (B.ball ∩ eBall u (10 * ρ)).Nonempty →
        B ∈ obstacleBalls 2.50 (holeList H) ∧ B ∈ obstacleBalls 2.50 (holeList G) := by
      intro B hB ⟨w, hwB, hwu⟩
      refine hcommon B hB fun hsub => ?_
      have := hwin u hu
      exact (eq_empty_iff_forall_notMem.mp this) w ⟨hwu, hsub hwB⟩
    ext B
    constructor
    · intro hB
      exact ⟨(key B (Or.inl hB.1) hB.2).2, hB.2⟩
    · intro hB
      exact ⟨(key B (Or.inr hB.1) hB.2).1, hB.2⟩
  have hposH : ∀ R ∈ obstacleBalls 2.50 (holeList H), 0 < R.radius := fun R hR =>
    retained_member_pos hd hH (holeList_isRescaledList hH.1) (by norm_num) le_rfl hR
  have hposG : ∀ R ∈ obstacleBalls 2.50 (holeList G), 0 < R.radius := fun R hR =>
    retained_member_pos hd hG (holeList_isRescaledList hG.1) (by norm_num) le_rfl hR
  have hsH : ∀ {u : PDE.Vec d}, u ∉ newZone 3.2 Nw → ∀ E ∈ holeSet H, u ∈ E.carrier →
      10 * E.rootRadius ≤ 10 * ρ ∧ E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius) :=
    fun hu E hE huE => hsmall n H hH hHG hu E hE huE
  have hsG : ∀ {u : PDE.Vec d}, u ∉ newZone 3.2 Nw → ∀ E ∈ holeSet G, u ∈ E.carrier →
      10 * E.rootRadius ≤ 10 * ρ ∧ E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius) :=
    fun hu E hE huE => hsmall (n + 1) G hG subset_rfl hu E hE huE
  have hne : ∀ D : Hole d, (D ∈ holeSet H ∨ D ∈ holeSet G) → D.carrier.Nonempty := by
    rintro D (hD | hD)
    · exact component_nonempty hD.1
    · exact component_nonempty hD.1
  have b2 : ∀ (m : ℕ) (H' : Set (Label d)), IsAdmissibleHierarchy S m H' → H' ⊆ G →
      ∀ D ∈ holeSet H', (D.carrier ∩ newZone 3.2 Nw).Nonempty → D.carrier ⊆ newZone 3.5 Nw := by
    intro m H' hH' hsub D hD ⟨v, hvD, hvZ⟩ z hzD
    obtain ⟨⟨β', hβ', hcen, hrad, _⟩, _, _, hcar⟩ := hroots m H' hH' D hD
    have hz1 : PDE.vecEuclideanNorm (z - D.rootCenter) < 1.01 * D.rootRadius := hcar hzD
    rcases hsub hβ' with hβH | hβN
    · have hR : D.rootRadius ≤ ρ := by
        have : 3 * (cRad d * β'.radius) ≤ ρ := old_root_radius_le hH hβH
        rw [hrad]
        exact this
      obtain ⟨β, hβ, hvβ⟩ := mem_iUnion₂.mp hvZ
      have hv1 : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.01 * D.rootRadius := hcar hvD
      have hv2 : PDE.vecEuclideanNorm (v - β.center) < 3.2 * (cRad d * β.radius) := hvβ
      have h3 := euclidean_dist_triangle z v β.center
      have h4 := euclidean_dist_triangle z D.rootCenter v
      rw [PDE.vecEuclideanNorm_sub_comm D.rootCenter v] at h4
      have h5 := hz β hβ
      have hRn : 0 ≤ D.rootRadius := by
        have := PDE.vecEuclideanNorm_nonneg (z - D.rootCenter)
        linarith only [this, hz1]
      refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
      change PDE.vecEuclideanNorm (z - β.center) < 3.5 * (cRad d * β.radius)
      nlinarith only [h3, h4, h5, hz1, hv1, hv2, hR, hρ0, hcd0, hrhat β hβ, hRn]
    · refine mem_iUnion₂.mpr ⟨β', hβN, ?_⟩
      rw [hcen, hrad] at hz1
      change PDE.vecEuclideanNorm (z - β'.center) < 3.5 * (cRad d * β'.radius)
      linarith only [hz1, hrhat β' hβN]
  refine ⟨fun D hD hdisj => ?_, fun D hD hmeet => ?_⟩
  · obtain ⟨u, hu⟩ := hne D hD
    have hu' : u ∉ newZone 3.2 Nw := fun h => (Set.disjoint_left.mp hdisj hu) h
    rcases hD with hD | hD
    · exact ⟨hD, mem_holeSet_of_agree' (hagree u hu') hposH (hsH hu') (hsG hu')
        (hrootex (n + 1) G hG) hD hu⟩
    · exact ⟨mem_holeSet_of_agree' (hagree u hu').symm hposG (hsG hu') (hsH hu')
        (hrootex n H hH) hD hu, hD⟩
  · rcases hD with hD | hD
    · exact b2 n H hH hHG D hD hmeet
    · exact b2 (n + 1) G hG subset_rfl D hD hmeet

end IsotropicDrift.Construction

end
