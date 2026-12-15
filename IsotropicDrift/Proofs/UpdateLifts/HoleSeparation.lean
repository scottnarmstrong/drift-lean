/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Geometry
public import IsotropicDrift.Construction.Configurations

/-!
# Holes: separation, local finiteness and complete incidence (Section 11)

"A hole meeting `𝒫_n^-` lies in it, and a hole missing it has positive distance from it
(Definition `d.attached`(ii), local finiteness)". Here the facts about holes alone, from
`UpdResGeom` (disjoint open holes in their screens, finitely many roots in a bounded set) and the
generation order of nearby holes (`d.attached`(ii)): the closures of distinct holes are disjoint,
the family of holes is locally finite, and a hole meeting the region `I(B)` of a set `B` lies in it
(complete incidence, Section 13).
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem us_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

private theorem us_norm_sub_le (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  have h := vecEuclideanNorm_add_le (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

private theorem us_mem_eBall_self {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

/-- A point of the closure of a set inside a ball lies in a slightly larger ball. -/
private theorem us_closure_near {c z w : Vec d} {r ε : ℝ} (hw : w ∈ eBall c r)
    (hz : w ∈ eBall z ε) : vecEuclideanNorm (z - c) < ε + r := by
  have h1 : vecEuclideanNorm (w - z) < ε := hz
  have h2 : vecEuclideanNorm (w - c) < r := hw
  have := us_norm_sub_le z w c
  rw [vecEuclideanNorm_sub_comm z w] at this
  linarith only [this, h1, h2]

/-- Points of the closure of a hole and a point near it. -/
private theorem us_exists_near {A : Set (Vec d)} {z : Vec d} (hz : z ∈ closure A) {ε : ℝ}
    (hε : 0 < ε) : ∃ w ∈ A, w ∈ eBall z ε := by
  obtain ⟨w, hwb, hwA⟩ := mem_closure_iff.mp hz _ (us_isOpen_eBall z ε) (us_mem_eBall_self hε)
  exact ⟨w, hwA, hwb⟩

/-- **Closures of distinct holes are disjoint** (the positive distance of `d.attached`(ii)),
from the generation order of holes that are close. -/
theorem holes_closure_disjoint {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st)
    (hgen : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D' ≠ D →
      (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty →
      holeRootGen st.labels D' < holeRootGen st.labels D)
    {D D' : Hole d} (hD : D ∈ holes p st.labels) (hD' : D' ∈ holes p st.labels) (hne : D ≠ D')
    {z : Vec d} (hz : z ∈ closure D.carrier) (hz' : z ∈ closure D'.carrier) : False := by
  obtain ⟨_, _, hR, _, hsub, _⟩ := hG.hole D hD
  obtain ⟨_, _, hR', _, hsub', _⟩ := hG.hole D' hD'
  have hε : 0 < 0.1 * min D.rootRadius D'.rootRadius := by
    have := lt_min hR hR'
    positivity
  obtain ⟨w, hwD, hwz⟩ := us_exists_near hz hε
  obtain ⟨w', hwD', hwz'⟩ := us_exists_near hz' hε
  have hmin := min_le_left D.rootRadius D'.rootRadius
  have hmin' := min_le_right D.rootRadius D'.rootRadius
  have hzD := us_closure_near (hsub hwD) hwz
  have hzD' := us_closure_near (hsub' hwD') hwz'
  have h1 : D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius) ⊆ D'.carrier := inter_subset_left
  have hlt1 : holeRootGen st.labels D' < holeRootGen st.labels D := by
    refine hgen D hD D' hD' hne.symm ⟨w', hwD', ?_⟩
    have h3 : vecEuclideanNorm (w' - z) < 0.1 * min D.rootRadius D'.rootRadius := hwz'
    have h4 := us_norm_sub_le w' z D.rootCenter
    show vecEuclideanNorm (w' - D.rootCenter) < 2.2 * D.rootRadius
    linarith only [h4, h3, hzD, hmin, hR]
  have hlt2 : holeRootGen st.labels D < holeRootGen st.labels D' := by
    refine hgen D' hD' D hD hne ⟨w, hwD, ?_⟩
    have h3 : vecEuclideanNorm (w - z) < 0.1 * min D.rootRadius D'.rootRadius := hwz
    have h4 := us_norm_sub_le w z D'.rootCenter
    show vecEuclideanNorm (w - D'.rootCenter) < 2.2 * D'.rootRadius
    linarith only [h4, h3, hzD', hmin', hR']
  exact absurd hlt1 (not_lt.mpr hlt2.le)

/-- The holes are locally finite (Section 11, "local finiteness"). -/
theorem holes_locallyFinite {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) :
    LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) := by
  intro x
  refine ⟨eBall x 1, (us_isOpen_eBall x 1).mem_nhds (us_mem_eBall_self one_pos), ?_⟩
  have hfin := hG.finite (Metric.closedBall x (1 + 1.01 * p.S.r n)) Metric.isBounded_closedBall
  refine (Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn hfin).subset ?_
  rintro ⟨D, hD⟩ ⟨y, hyD, hyx⟩
  obtain ⟨_, _, hR, hRn, hsub, _⟩ := hG.hole D hD
  refine ⟨hD, ?_⟩
  have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hsub hyD
  have h2 : vecEuclideanNorm (y - x) < 1 := hyx
  have h3 := us_norm_sub_le D.rootCenter y x
  rw [vecEuclideanNorm_sub_comm D.rootCenter y] at h3
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (norm_le_vecEuclideanNorm _).trans ?_
  linarith only [h1, h2, h3, hRn]

/-- **Complete incidence** (Section 13): a hole meeting the region `I(B)` lies in it. -/
theorem hole_subset_region_of_meets {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) {D : Hole d} (hD : D ∈ holes p st.labels) {B : Set (Vec d)}
    (h : (D.carrier ∩ region (holes p st.labels) B).Nonempty) :
    D.carrier ⊆ region (holes p st.labels) B := by
  obtain ⟨y, hyD, hyR⟩ := h
  obtain ⟨_, _, hR, _, hsub, _⟩ := hG.hole D hD
  have hball : D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius) := fun x hx => by
    have h : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hsub hx
    show vecEuclideanNorm (x - D.rootCenter) < 1.85 * D.rootRadius
    linarith only [h, hR]
  rcases hyR with hyB | hyU
  · exact fun x hx => Or.inr (mem_iUnion₂.mpr ⟨D, hD, mem_iUnion.mpr
      ⟨(⟨y, hball hyD, hyB⟩ : (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty), hx⟩⟩)
  · obtain ⟨D', hD', hy'⟩ := mem_iUnion₂.mp hyU
    obtain ⟨hinc, hyD'⟩ := mem_iUnion.mp hy'
    by_cases hDD : D = D'
    · subst hDD
      exact fun x hx => Or.inr (mem_iUnion₂.mpr ⟨D, hD', mem_iUnion.mpr ⟨hinc, hx⟩⟩)
    · exact absurd (hG.disjoint D hD D' hD' hDD) (not_disjoint_iff.mpr ⟨y, hyD, hyD'⟩)

/-- The first hypothesis of `trial_solve_exists_unique_regular` for a union of regions. -/
theorem hole_subset_of_meets_regions {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) {Pm : Set (Vec d)} {𝔅 : Set (Set (Vec d))}
    (hPm : ∀ x, x ∈ Pm ↔ ∃ B ∈ 𝔅, x ∈ region (holes p st.labels) B) :
    ∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm := by
  intro D hD hnd
  obtain ⟨x, hxD, hxP⟩ := Set.not_disjoint_iff.mp hnd
  obtain ⟨B, hB, hxB⟩ := (hPm x).mp hxP
  intro y hy
  exact (hPm y).mpr ⟨B, hB, hole_subset_region_of_meets hG hD ⟨x, hxD, hxB⟩ hy⟩

/-- The third hypothesis of `trial_solve_exists_unique_regular` for a union of regions: a hole
missing the union stays away from its closure. -/
theorem hole_away_from_closure_regions {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st)
    (hgen : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D' ≠ D →
      (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty →
      holeRootGen st.labels D' < holeRootGen st.labels D)
    {Pm : Set (Vec d)} {𝔅 : Set (Set (Vec d))}
    (hPm : ∀ x, x ∈ Pm ↔ ∃ B ∈ 𝔅, x ∈ region (holes p st.labels) B) :
    ∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm, z ∉ closure D.carrier := by
  intro D hD hdis z hzP hzD
  obtain ⟨_, hDc, hR, hRn, hsub, _⟩ := hG.hole D hD
  -- the nearby holes other than `D`
  set F : Set (Hole d) := {D' ∈ holes p st.labels | D' ≠ D ∧
    (D'.carrier ∩ eBall D.rootCenter (2 * D.rootRadius)).Nonempty} with hF
  have hFfin : F.Finite := by
    refine (hG.finite (Metric.closedBall D.rootCenter (2 * D.rootRadius + 1.01 * p.S.r n))
      Metric.isBounded_closedBall).subset ?_
    rintro D' ⟨hD', _, y, hyD', hyx⟩
    obtain ⟨_, _, _, hRn', hsub', _⟩ := hG.hole D' hD'
    refine ⟨hD', ?_⟩
    have h1 : vecEuclideanNorm (y - D'.rootCenter) < 1.01 * D'.rootRadius := hsub' hyD'
    have h2 : vecEuclideanNorm (y - D.rootCenter) < 2 * D.rootRadius := hyx
    have h3 := us_norm_sub_le D'.rootCenter y D.rootCenter
    rw [vecEuclideanNorm_sub_comm D'.rootCenter y] at h3
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (norm_le_vecEuclideanNorm _).trans ?_
    linarith only [h1, h2, h3, hRn']
  have hopen : IsOpen (eBall z (0.5 * D.rootRadius) ∩ ⋂ D' ∈ F, (closure D'.carrier)ᶜ) :=
    (us_isOpen_eBall _ _).inter (hFfin.isOpen_biInter fun D' _ => isClosed_closure.isOpen_compl)
  have hzmem : z ∈ eBall z (0.5 * D.rootRadius) ∩ ⋂ D' ∈ F, (closure D'.carrier)ᶜ := by
    refine ⟨us_mem_eBall_self (by positivity), mem_iInter₂.mpr fun D' hD'F hz' => ?_⟩
    exact holes_closure_disjoint hG hgen hD hD'F.1 (Ne.symm hD'F.2.1) hzD hz'
  obtain ⟨y, ⟨hyb, hyF⟩, hyP⟩ := mem_closure_iff.mp hzP _ hopen hzmem
  obtain ⟨w, hwD, hwz⟩ := us_exists_near hzD (show 0 < 0.1 * D.rootRadius by positivity)
  have hzc := us_closure_near (hsub hwD) hwz
  have hyz : vecEuclideanNorm (y - z) < 0.5 * D.rootRadius := hyb
  have hyc : vecEuclideanNorm (y - D.rootCenter) < 1.61 * D.rootRadius := by
    have h3 := us_norm_sub_le y z D.rootCenter
    linarith only [h3, hyz, hzc]
  obtain ⟨B, hB, hyB⟩ := (hPm y).mp hyP
  rcases hyB with hyB | hyU
  · -- `D` is incident to `B`, so lies in the union
    have hinc : D.carrier ⊆ region (holes p st.labels) B := fun x hx =>
      Or.inr (mem_iUnion₂.mpr ⟨D, hD, mem_iUnion.mpr
        ⟨(⟨y, show y ∈ eBall D.rootCenter (1.85 * D.rootRadius) by
            show vecEuclideanNorm (y - D.rootCenter) < 1.85 * D.rootRadius
            linarith only [hyc, hR], hyB⟩ :
          (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty), hx⟩⟩)
    exact Set.disjoint_left.mp hdis hDc ((hPm _).mpr ⟨B, hB, hinc hDc⟩)
  · obtain ⟨D', hD', hy'⟩ := mem_iUnion₂.mp hyU
    obtain ⟨_, hyD'⟩ := mem_iUnion.mp hy'
    by_cases hDD : D' = D
    · subst hDD
      exact Set.disjoint_left.mp hdis hyD' hyP
    · have hmem : D' ∈ F := ⟨hD', hDD, y, hyD', by
        show vecEuclideanNorm (y - D.rootCenter) < 2 * D.rootRadius
        linarith only [hyc, hR]⟩
      exact (mem_iInter₂.mp hyF D' hmem) (subset_closure hyD')

end IsotropicDrift.Construction

end
