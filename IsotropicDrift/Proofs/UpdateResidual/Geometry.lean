/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularUnity
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.OldComponentInHole
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The geometry used by the exact residuals of `p.update`

The facts about holes, root annuli and the partition of unity which are used in Step 1 of
the proof of `p.update` (Section 11), collected from the library hierarchy lemmas.
-/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The geometric facts about one admissible stage which the residual identities use
(Section 11). All of them follow from admissibility at a large base scale
(`updRes_geometry`). -/
structure UpdResGeom (p : ConstructionParams d) (n : ℕ) (st : State d) : Prop where
  hole : ∀ D ∈ holes p st.labels, IsOpen D.carrier ∧ D.rootCenter ∈ D.carrier ∧
    0 < D.rootRadius ∧ D.rootRadius ≤ p.S.r n ∧
    D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
    ∃ β ∈ st.labels, D.carrier ⊆ eBall β.center (4 * (cRad d * β.radius))
  disjoint : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D ≠ D' →
    Disjoint D.carrier D'.carrier
  finite : ∀ B : Set (Vec d), Bornology.IsBounded B →
    {D ∈ holes p st.labels | D.rootCenter ∈ B}.Finite
  root : ∀ i ∈ oldRoots p st, 0 < i.radius ∧
    (∃ D ∈ holes p st.labels, closedEBall i.center (1.7 * i.radius) ⊆ D.carrier) ∧
    tsupport (annularRamp p st i) ⊆ eBall i.center (1.39 * i.radius)
  scale : ∀ ν : ℕ, 1 ≤ substepScale p n (ν + 1) ∧
    p.S.r n ≤ substepScale p n (ν + 1) / 1000 ∧
    ∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ p.S.r n
  eta_support : ∀ (ν : ℕ) (z : Fin d → ℤ),
    tsupport (etaPart st (substepScale p n (ν + 1)) z) ⊆
      eBall (latticePoint z) (1.02 * substepScale p n (ν + 1))
  unity : ∀ (ν : ℕ) (z : Fin d → ℤ),
    ∀ x ∈ eBall (latticePoint z) (1.1 * substepScale p n (ν + 1)),
      piAnn p st x + ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z, lamAnn p st i x = 1
  index_finite : ∀ (s : ℝ) (z : Fin d → ℤ), (annIndex p st s z).Finite

private theorem updRes_root_in_old_component :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      ∀ i ∈ oldRoots p st, 0 < i.radius → ∃ E ∈ oldComponents st.labels,
        E.rootCenter = i.center ∧ E.rootRadius = i.radius := by
  apply forHierarchyScales_of_threshold 0
  intro _ _ _ _ _
  refine ⟨0, fun _ _ n st _ p i hi hr => ?_⟩
  obtain ⟨B, hB, rfl⟩ := hi.1
  let Bs := obstacleBalls 2.50 (nominalList st.labels)
  have hroot : IsRootBall Bs B := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hy⟩
    obtain ⟨B', h⟩ := mem_iUnion.mp hy
    obtain ⟨hB', hy'⟩ := mem_iUnion.mp h
    have hmem : B'.toLabel ∈ oldBalls p st.labels := ⟨B', hB'.1, rfl⟩
    exact Set.disjoint_left.mp (hi.2 B'.toLabel hmem hB'.2) hx hy'
  have hc : B.center ∈ B.ball := eBall_center_mem hr
  have hsub : B.ball ⊆ ballsUnion Bs := fun x hx => mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  let E := connectedComponentIn (ballsUnion Bs) B.center
  have hE : B.ball ⊆ E :=
    (eBall_preconnected B.center B.radius).subset_connectedComponentIn hc hsub
  exact ⟨⟨E, B.center, B.radius⟩, ⟨⟨B.center, hsub hc, rfl⟩, B, ⟨hB, hroot, hE⟩, rfl, rfl⟩,
    rfl, rfl⟩

/-- Admissibility at a large base scale gives all the facts of `UpdResGeom`. -/
theorem updRes_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      UpdResGeom (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n st := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
    (ForHierarchyScales.and (old_component_in_hole hd)
    (ForHierarchyScales.and updRes_root_in_old_component
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_add_lamAnn_annIndex_eq_one hd)
      (annIndex_finite hd)))))))))
  intro K α T ⟨hroots, hcomp, hold, hrootE, hramp, hscale, heta, hunity, hfin⟩ E η Λ n st hH
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hcarrier (D : Hole d) (hD : D ∈ holeSet st.labels) :
      D.carrier ∈ components (fixedObstacle 2.50 (holeList st.labels)) :=
    (hcomp n st.labels hH).1.1 ▸ mem_image_of_mem _ hD
  have hhole : ∀ D ∈ holeSet st.labels, IsOpen D.carrier ∧ D.rootCenter ∈ D.carrier ∧
      0 < D.rootRadius ∧ D.rootRadius ≤ T.r n ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
      ∃ β ∈ st.labels, D.carrier ⊆ eBall β.center (4 * (cRad d * β.radius)) := by
    intro D hD
    obtain ⟨⟨β, hβ, hc, hr, _⟩, hle, hin, hout⟩ := hroots n st.labels hH D hD
    have hβr : 0 < cRad d * β.radius := mul_pos (cRad_pos d) (hH.1.1 β hβ).1
    have hR : 0 < D.rootRadius := by
      rw [hr]
      exact mul_pos (by norm_num) hβr
    refine ⟨?_, hin (eBall_center_mem hR), hR, hle, hout, β, hβ, hout.trans ?_⟩
    · obtain ⟨x, _, hx⟩ := hcarrier D hD
      rw [← hx]
      exact (isOpen_ballsUnion _).connectedComponentIn
    · rw [← hc, hr]
      exact eBall_mono_radius _ (by linarith only [hβr])
  have hdisj : ∀ D ∈ holeSet st.labels, ∀ D' ∈ holeSet st.labels, D ≠ D' →
      Disjoint D.carrier D'.carrier := by
    intro D hD D' hD' hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ((hcomp n st.labels hH).1.2 hD hD' ?_)
    rw [← component_eq_at (hcarrier D hD) hx, ← component_eq_at (hcarrier D' hD') hx']
  refine ⟨hhole, hdisj, fun B hB => ?_, fun i hi => ?_, fun ν => ?_,
    fun ν z => ?_, fun ν z x hx => ?_, fun s z => hfin n st hH p s z⟩
  · have hinj : InjOn Hole.rootCenter {D ∈ holeSet st.labels | D.rootCenter ∈ B} := by
      intro D hD D' hD' he
      by_contra hne
      exact Set.disjoint_left.mp (hdisj D hD.1 D' hD'.1 hne) (hhole D hD.1).2.1
        (he ▸ (hhole D' hD'.1).2.1)
    refine Set.Finite.of_finite_image ?_ hinj
    refine ((hH.1.2 B hB).image Label.center).subset ?_
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨⟨β, hβ, hc, _⟩, _⟩ := hroots n st.labels hH D hD.1
    exact ⟨β, ⟨hβ, hc ▸ hD.2⟩, hc.symm⟩
  · have hr := ((hscale E η Λ n st hH 0).2.2.2 i hi).1
    obtain ⟨F, hF, hc, hrad⟩ := hrootE n st hH p i hi hr
    obtain ⟨⟨D, ⟨hD, hsub⟩, _⟩, _, h17⟩ := hold n st.labels hH F hF
    refine ⟨hr, ⟨D, hD, ?_⟩, hramp n st hH p i hi⟩
    rw [← hc, ← hrad]
    exact (h17 D hD hsub).1
  · obtain ⟨h1, h2, h3, _⟩ := hscale E η Λ n st hH ν
    exact ⟨h1, h2, h3⟩
  · obtain ⟨_, h2, h3, _⟩ := hscale E η Λ n st hH ν
    exact heta n st _ hH h2 h3 z
  · obtain ⟨h1, h2, _, h4⟩ := hscale E η Λ n st hH ν
    exact hunity n st hH p _ (zero_lt_one.trans_le h1)
      (fun i hi => ⟨(h4 i hi).1, (h4 i hi).2.2.trans h2⟩) z x hx

namespace UpdResGeom

variable {p : ConstructionParams d} {n : ℕ} {st : State d}

theorem scale_pos (h : UpdResGeom p n st) (ν : ℕ) : 0 < substepScale p n (ν + 1) :=
  zero_lt_one.trans_le (h.scale ν).1

theorem countable_holes (h : UpdResGeom p n st) : (holes p st.labels).Countable := by
  have : holes p st.labels = ⋃ k : ℕ,
      {D ∈ holes p st.labels | D.rootCenter ∈ Metric.closedBall (0 : Vec d) k} := by
    ext D
    refine ⟨fun hD => ?_, fun hD => ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_ge ‖D.rootCenter‖
      exact mem_iUnion.mpr ⟨k, hD, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hD
      exact hk.1
  rw [this]
  exact countable_iUnion fun k => (h.finite _ Metric.isBounded_closedBall).countable

/-- A root ball either lies in the hole `D`, or its `1.7`-ball misses `D`. -/
theorem root_dichotomy (h : UpdResGeom p n st) {D : Hole d} (hD : D ∈ holes p st.labels)
    {i : Label d} (hi : i ∈ oldRoots p st) (hn : ¬ eBall i.center i.radius ⊆ D.carrier)
    {x : Vec d} (hx : x ∈ D.carrier) : x ∉ closedEBall i.center (1.7 * i.radius) := by
  intro hxi
  obtain ⟨hr, ⟨D', hD', hsub⟩, _⟩ := h.root i hi
  have he : D' = D := by
    by_contra hne
    exact Set.disjoint_left.mp (h.disjoint D' hD' D hD hne) (hsub hxi) hx
  refine hn fun y hy => he ▸ hsub ?_
  exact (show vecEuclideanNorm (y - i.center) < i.radius from hy).le.trans
    (by linarith only [hr])

theorem annularRamp_eq_zero (h : UpdResGeom p n st) {i : Label d} (hi : i ∈ oldRoots p st)
    {x : Vec d} (hx : x ∉ closedEBall i.center (1.7 * i.radius)) :
    annularRamp p st i x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
  obtain ⟨hr, _, hs⟩ := h.root i hi
  exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hs hm).le.trans
    (by linarith only [hr])

theorem lamAnn_eq_zero (h : UpdResGeom p n st) {i : Label d} (hi : i ∈ oldRoots p st)
    {x : Vec d} (hx : x ∉ closedEBall i.center (1.7 * i.radius)) : lamAnn p st i x = 0 := by
  rw [lamAnn, h.annularRamp_eq_zero hi hx, zero_mul]

theorem not_mem_root_ball_of_off_holes (h : UpdResGeom p n st) {i : Label d}
    (hi : i ∈ oldRoots p st) {x : Vec d} (hx : x ∉ holeUnion p st) :
    x ∉ closedEBall i.center (1.7 * i.radius) := by
  intro hxi
  obtain ⟨_, ⟨D, hD, hsub⟩, _⟩ := h.root i hi
  exact hx (mem_iUnion₂.mpr ⟨D, hD, hsub hxi⟩)

theorem piAnn_eq_one_off_holes (h : UpdResGeom p n st) {x : Vec d} (hx : x ∉ holeUnion p st) :
    piAnn p st x = 1 := by
  refine finprod_mem_eq_one_of_forall_eq_one fun i hi => ?_
  rw [h.annularRamp_eq_zero hi (h.not_mem_root_ball_of_off_holes hi hx), sub_zero]

theorem eta_eq_zero (h : UpdResGeom p n st) (ν : ℕ) (z : Fin d → ℤ) {x : Vec d}
    (hx : x ∉ eBall (latticePoint z) (1.02 * substepScale p n (ν + 1))) :
    etaPart st (substepScale p n (ν + 1)) z x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => hx (h.eta_support ν z hm)

/-- `η_z` is constant on every hole (Section 11). -/
theorem eta_const (h : UpdResGeom p n st) {D : Hole d} (hD : D ∈ holes p st.labels) (s : ℝ)
    (z : Fin d → ℤ) {x : Vec d} (hx : x ∈ D.carrier) :
    etaPart st s z x = etaPart st s z D.rootCenter := by
  obtain ⟨_, hc, _, _, _, β, hβ, hsub⟩ := h.hole D hD
  have hle {y : Vec d} (hy : y ∈ D.carrier) :
      y ∈ closedEBall β.center (4 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < 4 * (cRad d * β.radius) from hsub hy).le
  exact etaPart_eq_on_collapsedBall st s z hβ (hle hx) (hle hc)

/-- `𝒲φ_z = φ_z - Σ_{i ∈ I_z} λ_i (φ_z - c_{zi})` on `B_{1.1S}(z)`. -/
theorem wPhi_eq (h : UpdResGeom p n st) (dat : UpdateData d) (σ : ℝ) (Pm : Set (Vec d))
    (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) {x : Vec d}
    (hx : x ∈ eBall (latticePoint z) (1.1 * substepScale p n (ν + 1))) :
    wPhi p dat n σ Pm st ω ν z x = trialPhi p dat n σ Pm st ω ν z x -
      ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
          meanPhiAnn p dat n σ Pm st ω ν z i) := by
  have hI := h.index_finite (substepScale p n (ν + 1)) z
  have hu := h.unity ν z x hx
  rw [finsum_mem_eq_finite_toFinset_sum _ hI] at hu
  rw [wPhi, finsum_mem_eq_finite_toFinset_sum _ hI, finsum_mem_eq_finite_toFinset_sum _ hI,
    eq_sub_of_add_eq hu]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end UpdResGeom

end IsotropicDrift.Construction

end
