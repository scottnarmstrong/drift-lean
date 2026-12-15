/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Locality
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ObstacleComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Ambient.EuclideanNorm

/-!
# Locality of the pending material

"If a hole `D ⊆ B_{1.01 r_D}(x_D)` of `I_n(B)` meets `V`, then `B` meets `V^{(3r)}`"
(Section 10), together with the locality of the holes near `V`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Subfamilies of admissible hierarchies are admissible. -/
theorem isAdmissibleHierarchy_subset {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H G : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hG : G ⊆ H) : IsAdmissibleHierarchy S n G := by
  refine ⟨⟨fun β hβ => hH.1.1 β (hG hβ), fun U hU =>
      (hH.1.2 U hU).subset fun β hβ => ⟨hG hβ.1, hβ.2⟩⟩,
    fun β hβ β' hβ' => hH.2.1 β (hG hβ) β' (hG hβ'),
    fun β hβ => hH.2.2.1 β (hG hβ), fun k y => ?_⟩
  exact (encard_mono (show {β ∈ G | β.generation = k ∧ β.center ∈ cube y (S.r k)} ⊆
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} from
    fun β hβ => ⟨hG hβ.1, hβ.2⟩)).trans (hH.2.2.2 k y)

/-- The numerical range of the rescaling factor of the hole list. -/
theorem holeList_scale_bounds (hd : 3 ≤ d) :
    1 ≤ 1.2 * cRad d ∧ 1.2 * cRad d ≤ 2 * cAttach d := by
  have hcr : (5 : ℝ) ≤ cRad d := by
    unfold cRad
    have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hc : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  exact ⟨by linarith only [hcr], by linarith only [hc, hcr]⟩

/-- A hole of `H` through `u` is a hole of `G` when the two retained families agree near `u`
and all holes through `u` are small. -/
private theorem mem_holeSet_of_agree {H G : Set (Label d)} {u : PDE.Vec d} {r : ℝ}
    (hagree : ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList H)) =
      ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList G)))
    (hpos : ∀ R ∈ obstacleBalls 2.50 (holeList H), 0 < R.radius)
    (hsmall : ∀ D ∈ holeSet H, 10 * D.rootRadius ≤ r ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hsmall' : ∀ D ∈ holeSet G, 10 * D.rootRadius ≤ r ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hroot : ∀ C ∈ components (ballsUnion (obstacleBalls 2.50 (holeList G))),
      ∃ R, IsRootIn (obstacleBalls 2.50 (holeList G)) C R)
    {D : Hole d} (hD : D ∈ holeSet H) (hu : u ∈ D.carrier) : D ∈ holeSet G := by
  set Bs := obstacleBalls 2.50 (holeList H) with hBs
  set Bs' := obstacleBalls 2.50 (holeList G) with hBs'
  have near {E : Hole d} (hr : 10 * E.rootRadius ≤ r)
      (hc : E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius)) (hu : u ∈ E.carrier) :
      E.carrier ⊆ eBall u r := by
    intro v hv
    have h1 : PDE.vecEuclideanNorm (v - E.rootCenter) < 1.01 * E.rootRadius := hc hv
    have h2 : PDE.vecEuclideanNorm (u - E.rootCenter) < 1.01 * E.rootRadius := hc hu
    have h3 := euclidean_dist_triangle v E.rootCenter u
    rw [PDE.vecEuclideanNorm_sub_comm E.rootCenter u] at h3
    have h4 := PDE.vecEuclideanNorm_nonneg (v - E.rootCenter)
    change PDE.vecEuclideanNorm (v - u) < r
    linarith only [h1, h2, h3, h4, hr]
  have transfer {A B : Set (LBall d)} (h : ballsMeeting (eBall u r) A =
      ballsMeeting (eBall u r) B) {Q : LBall d} (hQ : Q ∈ A) {w : PDE.Vec d}
      (hwQ : w ∈ Q.ball) (hw : w ∈ eBall u r) : Q ∈ B :=
    (show Q ∈ ballsMeeting (eBall u r) B from h ▸ ⟨hQ, w, hwQ, hw⟩).1
  have hC : D.carrier = connectedComponentIn (ballsUnion Bs) u := (component_eq_at hD.1 hu).symm
  have hDE : D.carrier ⊆ eBall u r := near (hsmall D hD).1 (hsmall D hD).2 hu
  have hsubG : D.carrier ⊆ ballsUnion Bs' := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := mem_ballsUnion_iff.mp (component_subset hD.1 hv)
    exact mem_ballsUnion_iff.mpr ⟨Q, transfer hagree hQ hvQ (hDE hv), hvQ⟩
  have huG : u ∈ ballsUnion Bs' := hsubG hu
  set C' := connectedComponentIn (ballsUnion Bs') u with hC'
  have hC'comp : C' ∈ components (ballsUnion Bs') := ⟨u, huG, rfl⟩
  have huC' : u ∈ C' := mem_connectedComponentIn huG
  have hCC' : D.carrier ⊆ C' :=
    (component_preconnected hD.1).subset_connectedComponentIn hu hsubG
  obtain ⟨R', hR'⟩ := hroot C' hC'comp
  have hD' : (⟨C', R'.center, R'.radius⟩ : Hole d) ∈ holeSet G :=
    ⟨hC'comp, R', hR', rfl, rfl⟩
  have hC'E : C' ⊆ eBall u r := near (hsmall' _ hD').1 (hsmall' _ hD').2 huC'
  have hC'C : C' ⊆ D.carrier := by
    rw [hC]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn huC' fun v hv => ?_
    obtain ⟨Q, hQ, hvQ⟩ := mem_ballsUnion_iff.mp (connectedComponentIn_subset _ _ hv)
    exact mem_ballsUnion_iff.mpr ⟨Q, transfer hagree.symm hQ hvQ (hC'E hv), hvQ⟩
  have heq : C' = D.carrier := Subset.antisymm hC'C hCC'
  have hsm := hsmall D hD
  obtain ⟨hcomp, R, hR, hcen, hrad⟩ := hD
  have hRpos := hpos R hR.1
  have hcenter : R.center ∈ D.carrier := hR.2.2 (eBall_center_mem hRpos)
  have hRG : R ∈ Bs' := transfer hagree hR.1 (eBall_center_mem hRpos) (hDE hcenter)
  refine ⟨heq ▸ hC'comp, R, ⟨hRG, ?_, hR.2.2⟩, hcen, hrad⟩
  refine eq_empty_of_forall_notMem fun w ⟨hw, hwhigh⟩ => ?_
  obtain ⟨Q, hQ, hwQ⟩ := mem_ballsUnion_iff.mp hwhigh
  have hwE : w ∈ eBall u r := by
    have h1 : PDE.vecEuclideanNorm (w - R.center) < 2.4 * R.radius := hw
    have h2 : PDE.vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hsm.2 hu
    rw [hcen, hrad, PDE.vecEuclideanNorm_sub_comm u] at h2
    have h3 := euclidean_dist_triangle w R.center u
    have h4 := hsm.1
    rw [hrad] at h4
    change PDE.vecEuclideanNorm (w - u) < r
    linarith only [h1, h2, h3, h4, hRpos]
  have hQH : Q ∈ Bs := transfer hagree.symm hQ.1 hwQ hwE
  have hmem : w ∈ eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation :=
    ⟨hw, mem_ballsUnion_iff.mpr ⟨Q, ⟨hQH, hQ.2⟩, hwQ⟩⟩
  rw [hR.2.1] at hmem
  exact hmem

/-- The pending material at a point of `V` is determined by the labels and pending entries
meeting `V^{(3 r_n)}`. -/
theorem pendingMaterial_local (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (Pend : Set (PendingEntry d)) (V : Set (PDE.Vec d)),
      ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * S.r n) V) H))
          (pendingMeeting (thicken (3 * S.r n) V) Pend)) := by
  have hg : ForHierarchyScales d (fun _ _ S => gammaStar S ≤ 1 / 30) := by
    apply forHierarchyScales_fixed_geometry
    intro K α S _ _ hp hsmall
    have h := small_gHole hp hsmall
    have hC : 1 ≤ 2 * cRad d * cAttach d := by
      have h1 : 1 ≤ cRad d := by
        unfold cRad
        linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [h1]) (one_le_cAttach d)
    have h2 : gammaStar S ≤ gHole S := le_mul_of_one_le_left (gammaStar_pos S).le hC
    exact h2.trans (h.trans (by norm_num))
  apply ForHierarchyScales.mono (ForHierarchyScales.and hg
    (ForHierarchyScales.and (hole_roots hd)
      (ForHierarchyScales.and (fixed_local hd) (fixed_obstacle_attached hd))))
  intro K α S ⟨hγ, hroots, hlocal, hatt⟩ n H hH Pend V u huV
  set r := S.r n with hr
  have hrpos : 0 < r := stage_radius_pos S n
  set U := thicken (3 * r) V with hU
  set G := labelsMeeting U H with hGdef
  have hGH : G ⊆ H := fun β hβ => hβ.1
  have hG : IsAdmissibleHierarchy S n G := isAdmissibleHierarchy_subset hH hGH
  obtain ⟨hA1, hA⟩ := holeList_scale_bounds hd
  have hsmall {I : Set (Label d)} (hI : IsAdmissibleHierarchy S n I) :
      ∀ D ∈ holeSet I, 10 * D.rootRadius ≤ r ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
    intro D hD
    obtain ⟨⟨β, hβ, _, hrad, _⟩, _, _, hsub⟩ := hroots n I hI D hD
    refine ⟨?_, hsub⟩
    have h1 := label_radius_le_stage_mul S hI hβ
    have h2 := (stage_radius_strictMono S).monotone (hI.1.1 β hβ).2.2
    have h3 : gammaStar S * S.r β.generation ≤ 1 / 30 * r :=
      mul_le_mul hγ h2 (stage_radius_pos S _).le (by norm_num)
    rw [hrad]
    linarith only [h1, h3]
  have hattached {I : Set (Label d)} (hI : IsAdmissibleHierarchy S n I) :=
    (hatt n I hI _ hA1 hA _ (holeList_isRescaledList hI.1) 2.50 (by norm_num) le_rfl).2.2.1
  have hpos {I : Set (Label d)} (hI : IsAdmissibleHierarchy S n I) :
      ∀ R ∈ obstacleBalls 2.50 (holeList I), 0 < R.radius := fun R hR =>
    retained_member_pos hd hI (holeList_isRescaledList hI.1) (by norm_num) le_rfl hR
  have hroot {I : Set (Label d)} (hI : IsAdmissibleHierarchy S n I) :
      ∀ C ∈ components (ballsUnion (obstacleBalls 2.50 (holeList I))),
        ∃ R, IsRootIn (obstacleBalls 2.50 (holeList I)) C R := fun C hC =>
    ((hattached hI).2.2.1 C hC).1.exists
  have hagree : ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList H)) =
      ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList G)) := by
    refine hlocal n H hH _ hA1 hA _ (holeList_isRescaledList hH.1) 2.50 (by norm_num) le_rfl
      G _ hG (holeList_isRescaledList hG.1) (eBall u r) ?_
    ext c
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hnear⟩
      refine ⟨⟨β, ?_, rfl⟩, hnear⟩
      have hclose : eucInfDist β.center (eBall u r) < ENNReal.ofReal (3 / 2 * r) :=
        hnear.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mpr
          ⟨by linarith only [hrpos], by linarith only [hrpos]⟩)
      unfold eucInfDist at hclose
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hclose
      obtain ⟨hyE, hy⟩ := iInf_lt_iff.mp hy
      have h1 := (ENNReal.ofReal_lt_ofReal_iff'.mp hy).1
      have h2 : PDE.vecEuclideanNorm (y - u) < r := hyE
      have h3 := euclidean_dist_triangle β.center y u
      have h4 : dist β.center u < 3 * r := by
        rw [dist_eq_norm]
        exact (PDE.norm_le_vecEuclideanNorm _).trans_lt (by linarith only [h1, h2, h3, hrpos])
      exact ⟨hβ, β.center, eBall_center_mem (hH.1.1 β hβ).1, Or.inr ⟨u, huV, h4⟩⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hnear⟩
      exact ⟨⟨β, hGH hβ, rfl⟩, hnear⟩
  have hholes {D : Hole d} (hu : u ∈ D.carrier) : D ∈ holeSet H ↔ D ∈ holeSet G :=
    ⟨fun hD => mem_holeSet_of_agree hagree (hpos hH) (hsmall hH) (hsmall hG) (hroot hG) hD hu,
      fun hD => mem_holeSet_of_agree hagree.symm (hpos hG) (hsmall hG) (hsmall hH) (hroot hH)
        hD hu⟩
  have huU : u ∈ U := Or.inl huV
  have hmeet {D : Hole d} (hD : D ∈ holeSet H) (hu : u ∈ D.carrier) (e : PendingEntry d)
      (h : (eBall D.rootCenter (1.85 * D.rootRadius) ∩
        eBall e.baseCenter e.baseRadius).Nonempty) :
      (eBall e.baseCenter e.baseRadius ∩ U).Nonempty := by
    obtain ⟨w, hwD, hwB⟩ := h
    refine ⟨w, hwB, Or.inr ⟨u, huV, ?_⟩⟩
    have h1 : PDE.vecEuclideanNorm (w - D.rootCenter) < 1.85 * D.rootRadius := hwD
    have h2 : PDE.vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius :=
      (hsmall hH D hD).2 hu
    rw [PDE.vecEuclideanNorm_sub_comm u] at h2
    have h3 := euclidean_dist_triangle w D.rootCenter u
    have h4 := (hsmall hH D hD).1
    have h5 := PDE.vecEuclideanNorm_nonneg (w - D.rootCenter)
    rw [dist_eq_norm]
    exact (PDE.norm_le_vecEuclideanNorm _).trans_lt
      (by linarith only [h1, h2, h3, h4, h5, hrpos])
  simp only [pendingMaterial, region, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨e, he, hu | ⟨D, hD, hint, hu⟩⟩
    · exact ⟨e, ⟨he, u, hu, huU⟩, Or.inl hu⟩
    · exact ⟨e, ⟨he, hmeet hD hu e hint⟩, Or.inr ⟨D, (hholes hu).mp hD, hint, hu⟩⟩
  · rintro ⟨e, he, hu | ⟨D, hD, hint, hu⟩⟩
    · exact ⟨e, he.1, Or.inl hu⟩
    · exact ⟨e, he.1, Or.inr ⟨D, (hholes hu).mpr hD, hint, hu⟩⟩

end IsotropicDrift.Construction

end
