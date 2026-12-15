/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Cutoffs
public import IsotropicDrift.Foundations.PatchA.Defs
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The cutoffs of `l.patch` at a hole for two agreeing hierarchies (Section 11)

The cutoffs `ζ_{D'}`, `Π_D`, `ω_i`, the index set `I`, the obstacle on the annuli and the sweep
domain `V_A` at a hole `D` are determined by the labels within `130 r_n` of `x_D` (and `V_A` by
the balls of the enlargement meeting `B_{1.65 r_D}(x_D)`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations.PatchA

variable {d : ℕ}

/-- A component of a union of labelled balls contained in `E` is a component of the other
union, if the labelled balls meeting `E` agree. -/
theorem subLoc_labelComponent_transfer {Bs Bs' : Set (Label d)} {E : Set (Vec d)}
    (hE : labelsMeeting E Bs = labelsMeeting E Bs') {x : Vec d} (hx : x ∈ ballsSet Bs)
    (hsub : connectedComponentIn (ballsSet Bs) x ⊆ E) :
    x ∈ ballsSet Bs' ∧
      connectedComponentIn (ballsSet Bs') x = connectedComponentIn (ballsSet Bs) x := by
  set C := connectedComponentIn (ballsSet Bs) x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCW : C ⊆ ballsSet Bs' := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
    have hB' : B ∈ labelsMeeting E Bs' := hE ▸ ⟨hB, y, hyB, hsub hy⟩
    exact mem_iUnion₂.mpr ⟨B, hB'.1, hyB⟩
  have hx' : x ∈ ballsSet Bs' := hCW hxC
  refine ⟨hx', Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hxC hCW)⟩
  have hopen : IsOpen C := (isOpen_biUnion fun B _ =>
    eBall_isOpen B.center B.radius).connectedComponentIn
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨x, mem_connectedComponentIn hx', hxC⟩ ?_
  rintro y ⟨hyC, hy⟩
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
  obtain ⟨z, hzB, hzC⟩ := mem_closure_iff.mp hyC (eBall B.center B.radius) (eBall_isOpen _ _) hyB
  have hB' : B ∈ labelsMeeting E Bs := hE.symm ▸ ⟨hB, z, hzB, hsub hzC⟩
  have hBW : eBall B.center B.radius ⊆ ballsSet Bs := fun w hw =>
    mem_iUnion₂.mpr ⟨B, hB'.1, hw⟩
  have hBz : eBall B.center B.radius ⊆ connectedComponentIn (ballsSet Bs) z :=
    (eBall_preconnected B.center B.radius).subset_connectedComponentIn hzB hBW
  rw [hC, connectedComponentIn_eq hzC]
  exact hBz hyB

/-- The sweep domain `V_A` of `l.patch` is determined by the balls of the outer enlargement
meeting a set which contains the hole. -/
theorem subLoc_patchVA_eq {p : ConstructionParams d} {n tr : ℕ} {H H' : Set (Label d)}
    {D : Hole d} {E : Set (Vec d)} (hD : D.carrier ⊆ E)
    (hW : labelsMeeting E (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) =
      labelsMeeting E (dilatedBalls p n H' ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) :
    patchVA p n H tr D = patchVA p n H' tr D := by
  have key {H H' : Set (Label d)}
      (hW : labelsMeeting E (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) =
        labelsMeeting E (dilatedBalls p n H' ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) :
      patchVA p n H tr D ⊆ patchVA p n H' tr D := by
    intro y hy
    unfold patchVA at hy ⊢
    simp only [mem_iUnion] at hy ⊢
    obtain ⟨x, ⟨hx, hsub⟩, hy⟩ := hy
    have h := subLoc_labelComponent_transfer hW hx (hsub.trans hD)
    exact ⟨x, ⟨h.1, h.2.subset.trans hsub⟩, h.2.symm ▸ hy⟩
  exact Subset.antisymm (key hW) (key hW.symm)

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {H H' : Set (Label d)}

include F

/-- **The cutoff `ζ_{D'}` is local** (Section 11): it is determined by the labels within `120 r_n` of
`x_{D'}`. -/
theorem holeCutoff_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H)
    (hlab : SubLocLabels H H' D.rootCenter (120 * p.S.r n)) :
    holeCutoff p H D = holeCutoff p H' D := by
  have hr := F.r_pos n
  have h14 := F.fourteen_le_cRad
  have hCA := F.cRad_le_cAttach
  have hR := F.hole_radius_pos hH hD
  have hRr := F.hole_radius_le hH hD
  have hD' : D ∈ holes p H' :=
    (F.hole_transfer hH hH' hD hlab (by linarith only [hr])).1
  have hgenD : holeGen p H D = holeGen p H' D :=
    F.holeGen_transfer hH hH' hD hlab (by linarith only [hr])
  funext y
  by_cases hy : vecEuclideanNorm (y - D.rootCenter) < 1.39 * D.rootRadius
  swap
  · have zero {J : Set (Label d)} (hJ : IsAdmissibleHierarchy p.S n J) (hDJ : D ∈ holes p J) :
        holeCutoff p J D y = 0 := by
      have G := F.patchGeom n J hJ D hDJ 0 (Or.inl rfl)
      by_contra h0
      exact hy (G.support D hDJ (subset_tsupport _ h0))
    rw [zero hH hD, zero hH' hD']
  let G (J : Set (Label d)) : Set (Label d) :=
    {β ∈ J | ∃ D'' ∈ holes p J, holeGen p J D'' < holeGen p J D ∧
      D''.rootCenter = β.center ∧ D''.rootRadius = 3 * (cRad d * β.radius)}
  have hfam (J : Set (Label d)) (hJ : IsAdmissibleHierarchy p.S n J) :
      {q | ∃ D'' ∈ holes p J, holeGen p J D'' < holeGen p J D ∧
          q = (D''.rootCenter, 1.65 * D''.rootRadius)} =
        (fun β : Label d => (β.center, 1.65 * (3 * (cRad d * β.radius)))) '' G J := by
    ext q
    constructor
    · rintro ⟨D'', hD'', hgen, rfl⟩
      obtain ⟨⟨β, hβ, hc, hrad, -⟩, -⟩ := F.holeRoots n J hJ D'' hD''
      exact ⟨β, ⟨hβ, D'', hD'', hgen, hc, hrad⟩, by simp only [hc, hrad]⟩
    · rintro ⟨β, ⟨-, D'', hD'', hgen, hc, hrad⟩, rfl⟩
      exact ⟨D'', hD'', hgen, by simp only [hc, hrad]⟩
  have hsmall (J : Set (Label d)) (hJ : IsAdmissibleHierarchy p.S n J) (β : Label d)
      (hβ : β ∈ J) : 1.65 * (3 * (cRad d * β.radius)) ≤ 4.95 * p.S.r n := by
    have h := F.cRad_radius_le hJ hβ
    linarith only [h]
  have hq := F.quot_trunc_eq hH hH' (G := G H) (G' := G H') (fun _ h => h.1) (fun _ h => h.1)
    (A := 4.95 * cRad d) (ρ := fun β => 1.65 * (3 * (cRad d * β.radius)))
    (by linarith only [h14]) (by
      have h1 : (2.5 : ℝ) ≤ cAttach d := by linarith only [h14, hCA]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * cRad d by linarith only [h14])
      linarith only [h2, h14])
    (fun β hβ => by
      have h1 : (1 : ℝ) ≤ 4.95 * cRad d := by linarith only [h14]
      have := le_mul_of_one_le_left hβ.le h1
      linarith only [this])
    (fun β _ => le_of_eq (by ring)) (σ := 50 * p.S.r n) (R := 4.95 * p.S.r n)
    (by positivity) (hsmall _ hH) (hsmall _ hH') (by linarith only [hr]) y D.rootCenter
    (fun β hβ => by
      have hβD : vecEuclideanNorm (β.center - D.rootCenter) ≤ 107 * p.S.r n := by
        have h1 := norm_sub_triangle β.center y D.rootCenter
        linarith only [h1, hβ, hy, hRr, hr]
      have hiff := hlab β (hβD.trans (by linarith only [hr]))
      have key {J J' : Set (Label d)} (hJ : IsAdmissibleHierarchy p.S n J)
          (hJ' : IsAdmissibleHierarchy p.S n J')
          (hl : SubLocLabels J J' D.rootCenter (120 * p.S.r n))
          (hg : holeGen p J D = holeGen p J' D) (hm : β ∈ J') (h : β ∈ G J) : β ∈ G J' := by
        obtain ⟨-, D'', hD'', hgen, hc, hrad⟩ := h
        have hl'' : SubLocLabels J J' D''.rootCenter (6 * p.S.r n) := by
          refine hl.shift ?_
          rw [hc]
          linarith only [hβD, hr]
        refine ⟨hm, D'', (F.hole_transfer hJ hJ' hD'' hl'' le_rfl).1, ?_, hc, hrad⟩
        rwa [← F.holeGen_transfer hJ hJ' hD'' hl'' le_rfl, ← hg]
      exact ⟨fun h => key hH hH' hlab hgenD (hiff.mp h.1) h,
        fun h => key hH' hH hlab.symm hgenD.symm (hiff.mpr h.1) h⟩)
  unfold holeCutoff
  rw [hfam H hH, hfam H' hH']
  refine subLoc_ramp_congr_min (σ := 50 * p.S.r n / D.rootRadius) (by norm_num) ?_ ?_
  · rw [le_div_iff₀ hR]
    linarith only [hRr, hr]
  · rw [min_div_div_right hR.le, min_div_div_right hR.le, hq]

/-- A hole of `I ∪ {D}` is rooted within `2.5 r_n` of `x_D`. -/
theorem insert_patchI_near (hH : IsAdmissibleHierarchy p.S n H) {D D' : Hole d}
    (hD : D ∈ holes p H) (hD' : D' ∈ insert D (patchI p H D)) :
    D' ∈ holes p H ∧ vecEuclideanNorm (D'.rootCenter - D.rootCenter) ≤ 2.5 * p.S.r n := by
  have hr := F.r_pos n
  rcases hD' with rfl | ⟨hD', -, y, hy, hyB⟩
  · exact ⟨hD, by rw [subLoc_norm_self]; positivity⟩
  refine ⟨hD', ?_⟩
  have h1 : vecEuclideanNorm (y - D'.rootCenter) < 1.01 * D'.rootRadius :=
    F.hole_subset_ball hH hD' hy
  have h2 : vecEuclideanNorm (y - D.rootCenter) < 1.4 * D.rootRadius := hyB
  have h3 := norm_sub_triangle D'.rootCenter y D.rootCenter
  rw [vecEuclideanNorm_sub_comm D'.rootCenter y] at h3
  have h4 := F.hole_radius_le hH hD
  have h5 := F.hole_radius_le hH hD'
  linarith only [h1, h2, h3, h4, h5, hr]

/-- The index set `I` of `l.patch` is local. -/
theorem patchI_eq (hH : IsAdmissibleHierarchy p.S n H) (hH' : IsAdmissibleHierarchy p.S n H')
    {D : Hole d} (hD : D ∈ holes p H) (hD' : D ∈ holes p H')
    (hlab : SubLocLabels H H' D.rootCenter (10 * p.S.r n)) :
    patchI p H D = patchI p H' D := by
  have hr := F.r_pos n
  have key {J J' : Set (Label d)} (hJ : IsAdmissibleHierarchy p.S n J)
      (hJ' : IsAdmissibleHierarchy p.S n J') (hDJ : D ∈ holes p J)
      (hl : SubLocLabels J J' D.rootCenter (10 * p.S.r n)) :
      patchI p J D ⊆ patchI p J' D := by
    intro E hE
    obtain ⟨hEJ, hnear⟩ := F.insert_patchI_near hJ hDJ (mem_insert_of_mem D hE)
    have hl' : SubLocLabels J J' E.rootCenter (6 * p.S.r n) :=
      hl.shift (by linarith only [hnear, hr])
    exact ⟨(F.hole_transfer hJ hJ' hEJ hl' le_rfl).1, hE.2⟩
  exact Subset.antisymm (key hH hH' hD hlab) (key hH' hH hD' hlab.symm)

/-- All the cutoffs and index sets of `l.patch` at `D` agree, if the labels agree within
`130 r_n` of `x_D`. -/
theorem patchCutoffs_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H)
    (hlab : SubLocLabels H H' D.rootCenter (130 * p.S.r n)) :
    D ∈ holes p H' ∧ patchI p H D = patchI p H' D ∧
      (∀ D' ∈ insert D (patchI p H D), holeCutoff p H D' = holeCutoff p H' D' ∧
        holeGen p H D' = holeGen p H' D') ∧
      patchPi p H D = patchPi p H' D ∧
      (∀ D' ∈ insert D (patchI p H D), patchOmega p H D D' = patchOmega p H' D D') := by
  have hr := F.r_pos n
  have hD' : D ∈ holes p H' :=
    (F.hole_transfer hH hH' hD hlab (by linarith only [hr])).1
  have hI := F.patchI_eq hH hH' hD hD' (hlab.mono (by linarith only [hr]))
  have hcut : ∀ D' ∈ insert D (patchI p H D), holeCutoff p H D' = holeCutoff p H' D' ∧
      holeGen p H D' = holeGen p H' D' := by
    intro E hE
    obtain ⟨hEH, hnear⟩ := F.insert_patchI_near hH hD hE
    have hl : SubLocLabels H H' E.rootCenter (120 * p.S.r n) :=
      hlab.shift (by linarith only [hnear, hr])
    exact ⟨F.holeCutoff_eq hH hH' hEH hl,
      F.holeGen_transfer hH hH' hEH hl (by linarith only [hr])⟩
  refine ⟨hD', hI, hcut, ?_, fun D' hD'' => ?_⟩
  · funext x
    unfold patchPi
    rw [← hI]
    exact finprod_mem_congr rfl fun E hE => by rw [(hcut E (mem_insert_of_mem D hE)).1]
  · funext x
    unfold patchOmega
    rw [(hcut D' hD'').1, ← hI]
    refine congrArg _ (finprod_mem_congr rfl fun E hE => ?_)
    rw [(hcut D' hD'').2, (hcut E (mem_insert_of_mem D hE)).2,
      (hcut E (mem_insert_of_mem D hE)).1]

/-- The obstacle `K` of the holes agrees at the points near `D`. -/
theorem mem_obstacle_holeBalls_iff (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H)
    (hD' : D ∈ holes p H') {x : Vec d}
    (hlab : SubLocLabels H H' x (10 * p.S.r n)) :
    x ∈ obstacleSet (holeBalls p H) ↔ x ∈ obstacleSet (holeBalls p H') := by
  have G := F.patchGeom n H hH D hD 0 (Or.inl rfl)
  have G' := F.patchGeom n H' hH' D hD' 0 (Or.inl rfl)
  unfold obstacleSet
  rw [G.union_eq, G'.union_eq]
  let st : State d := ⟨⟨0, 0, 0, 0⟩, H, ∅⟩
  let st' : State d := ⟨⟨0, 0, 0, 0⟩, H', ∅⟩
  exact ⟨F.mem_closure_holeUnion_transfer (st := st) (st' := st') hH hH' hlab le_rfl,
    F.mem_closure_holeUnion_transfer (st := st') (st' := st) hH' hH hlab.symm le_rfl⟩

/-- The balls of the holes meeting the annulus `A⁺` of a hole are local. -/
theorem labelsMeeting_holeBalls_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H)
    (hlab : SubLocLabels H H' D.rootCenter (4 * p.S.r n)) :
    labelsMeeting (clearAplus D.rootCenter D.rootRadius) (holeBalls p H) =
      labelsMeeting (clearAplus D.rootCenter D.rootRadius) (holeBalls p H') := by
  have hr := F.r_pos n
  have hR := F.hole_radius_pos hH hD
  have hRr := F.hole_radius_le hH hD
  have hsub : clearAplus D.rootCenter D.rootRadius ⊆ eBall D.rootCenter (2 * p.S.r n) :=
    fun x hx => by
      have h3 := hx.2
      change vecEuclideanNorm (x - D.rootCenter) < 2 * p.S.r n
      linarith only [h3, hRr, hr]
  have key {J J' : Set (Label d)} (hJ : IsAdmissibleHierarchy p.S n J)
      (hJ' : IsAdmissibleHierarchy p.S n J')
      (hl : SubLocLabels J J' D.rootCenter (4 * p.S.r n)) :
      labelsMeeting (clearAplus D.rootCenter D.rootRadius) (holeBalls p J) ⊆
        labelsMeeting (clearAplus D.rootCenter D.rootRadius) (holeBalls p J') := by
    rintro β ⟨⟨B, hB, rfl⟩, y, hyβ, hyA⟩
    have heq := F.holeMeeting_eq hJ hJ' (s := 2 * p.S.r n) hl (by linarith only [hr])
    have h : B ∈ ballsMeeting (eBall D.rootCenter (2 * p.S.r n))
        (obstacleBalls 2.50 (holeList J')) := heq ▸ ⟨hB, y, hyβ, hsub hyA⟩
    exact ⟨⟨B, h.1, rfl⟩, y, hyβ, hyA⟩
  exact Subset.antisymm (key hH hH' hlab) (key hH' hH hlab.symm)

end SubLocScales

end IsotropicDrift.Construction

end
