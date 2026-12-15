/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Proofs.Hierarchy.Scales
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateMeasGeometry.Cutoffs
import IsotropicDrift.Proofs.UpdateMeasGeometry.Holes
import IsotropicDrift.Proofs.UpdateMeasGeometry.Obstacles
import IsotropicDrift.Proofs.UpdateMeasGeometry.Sets
import IsotropicDrift.Proofs.UpdateMeasPatch.Main
import IsotropicDrift.Proofs.UpdateMeasPatch.Nonlinear
import IsotropicDrift.Proofs.UpdateMeasPatch.SweepGeometry

/-!
# The compact corrections of a random admissible hierarchy are measurable

For a random admissible hierarchy `H ω` at stage `n` (measurable in the configuration
`σ`-algebra) and a random hole `D ω ∈ 𝒟(H ω)` with measurable root data, all the geometry
hypotheses of `measurable_patchOut` and `measurable_patchOut_nonlinear` hold
(`patch_geometry_inputs`): the listing of the neighbours `I`, the joint measurability of the
cutoffs, of the carriers and of the annuli off the obstacle, the listings of the balls and the
nesting and local finiteness of the sweep pair (Section 11).  The resulting
measurability of the compact corrections is `measurable_patchOut_of_hierarchy` and
`measurable_patchOut_nonlinear_of_hierarchy`.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields IsotropicDrift.Proofs.UpdateMeasGeometry PDE

universe u

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ}

/-- **The geometry inputs of the measurability of `l.patch`** for a random admissible
hierarchy. -/
theorem patch_geometry_inputs (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n tr : ℕ) (H : Ω → Set (Label d)),
      (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H → (tr = 0 ∨ tr = 2) →
      ∀ (D : Ω → Hole d), (∀ ω, D ω ∈ holes p (H ω)) →
      (Measurable fun ω => (D ω).rootCenter) → (Measurable fun ω => (D ω).rootRadius) →
      ∃ (Dl : ℕ → Ω → Hole d) (I : Ω → Set ℕ),
        (∀ i, MeasurableSet {ω | i ∈ I ω}) ∧
        (∀ ω, InjOn (fun i => Dl i ω) (I ω)) ∧
        (∀ ω, (fun i => Dl i ω) '' I ω = patchI p (H ω) (D ω)) ∧
        (∀ i, Measurable fun ω => (Dl i ω).rootCenter) ∧
        (∀ i, Measurable fun ω => (Dl i ω).rootRadius) ∧
        (∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω)) ∧
        (Measurable fun ω => holeGen p (H ω) (D ω)) ∧
        MeasurableSet {q : Ω × Vec d | q.2 ∈ (D q.1).carrier} ∧
        (Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (D q.1) q.2) ∧
        (∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2) ∧
        (∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈
          clearA (Dl i q.1).rootCenter (Dl i q.1).rootRadius \
            obstacleSet (holeBalls p (H q.1))}) ∧
        HasMeasListing (fun ω => holeBalls p (H ω)) ∧
        HasMeasListing (fun ω =>
          dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩) ∧
        HasMeasListing (fun ω =>
          dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) ∧
        (∀ ω, ballsSet (dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩) ⊆
          ballsSet (dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) ∧
        (∀ ω, ∀ β ∈ dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩,
          ∃ γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩,
            0 < γ.radius ∧ eBall γ.center γ.radius ⊆ eBall β.center β.radius) ∧
        (∀ ω, {γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ |
          γ.center ∈ (D ω).carrier ∧ 0 < γ.radius}.Finite) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and
    (hasMeasListing_oldObstacle_holeObstacle.{u} hd)
    (ForHierarchyScales.and (hasMeasListing_holeBalls.{u} hd)
      (ForHierarchyScales.and (hasMeasListing_dilatedBalls.{u} hd)
        (ForHierarchyScales.and (patch_sweep_geometry hd) (hole_roots hd)))))
  intro K α S ⟨hObs, hHB, hDil, hSw, hRoots⟩ Ω _ p n tr H hH hm htr D hD hc hr
  have hH' : ∀ ω, IsAdmissibleHierarchy S (n + 1) (H ω) := fun ω =>
    admissibleHierarchy_mono_stage (hH ω) (Nat.le_succ n)
  have hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)) :=
    (hObs n H hH hm).2
  have hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius := fun ω =>
    holeObstacle_radius_pos hd (hH ω)
  have hHBl := hHB p n H hH hm
  obtain ⟨Dh, J, hDh, hDc, hDr, hDg, -, hDcar, hJ, hinj, himg⟩ :=
    exists_hole_listing (p := p) hB hpos
  -- `D ω` is the hole of its root data
  have hDe : ∀ ω, D ω = holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H ω))))
      (D ω).rootCenter (D ω).rootRadius := by
    intro ω
    have h := hD ω
    rw [holes_eq_image (p := p) (hpos ω)] at h
    obtain ⟨q, -, hq⟩ := h
    rw [← hq]
    rfl
  set I : Ω → Set ℕ := fun ω => {j ∈ J ω | Dh j ω ∈ patchI p (H ω) (D ω)} with hI
  have hIm : ∀ j, MeasurableSet {ω | j ∈ I ω} := by
    intro j
    have h := measurableSet_patchNeighbour (X := Ω) (H := H) hB (φ := fun ω => ω)
      (c := fun ω => (D ω).rootCenter) (r := fun ω => (D ω).rootRadius) measurable_id hc hr
    have hf : Measurable fun ω => (ω, ((Dh j ω).rootCenter, (Dh j ω).rootRadius)) :=
      measurable_id.prodMk ((hDc j).prodMk (hDr j))
    have hmem : ∀ ω, j ∈ J ω → (Dh j ω ∈ patchI p (H ω) (D ω) ↔
        Dh j ω ≠ D ω ∧ ((Dh j ω).carrier ∩
          eBall (D ω).rootCenter (1.4 * (D ω).rootRadius)).Nonempty) := by
      intro ω hj
      have hh : Dh j ω ∈ holes p (H ω) := himg ω ▸ mem_image_of_mem _ hj
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hh, h.1, h.2⟩⟩
    have h2 := (hJ j).inter (hf h)
    convert h2 using 1
    refine Set.ext fun ω => and_congr_right fun hj => (hmem ω hj).trans ?_
    simp only [mem_preimage, mem_ofPred_eq]
    rw [← hDh j ω, ← hDe ω]
  have hcut : ∀ (E : Ω → Hole d), (∀ ω, E ω =
        holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H ω))))
          (E ω).rootCenter (E ω).rootRadius) →
      (Measurable fun ω => (E ω).rootCenter) → (Measurable fun ω => (E ω).rootRadius) →
      Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (E q.1) q.2 := by
    intro E hE hEc hEr
    have h := measurable_holeCutoff (X := Ω × Vec d) (p := p) (H := H) hB hpos
      (φ := Prod.fst) (c := fun q => (E q.1).rootCenter) (r := fun q => (E q.1).rootRadius)
      (y := Prod.snd) measurable_fst (hEc.comp measurable_fst) (hEr.comp measurable_fst)
      measurable_snd
    convert h using 1
    funext q
    rw [← hE q.1]
  have hsw := fun ω => hSw p n (H ω) (hH ω) tr htr
  refine ⟨Dh, I, hIm, fun ω => (hinj ω).mono fun _ h => h.1, fun ω => ?_, hDc, hDr, hDg,
    ?_, ?_, hcut D hDe hc hr, fun j => hcut (Dh j) (hDh j) (hDc j) (hDr j), fun j => ?_,
    hHBl, hDil p n H hH' hm _, hDil p n H hH' hm _, fun ω => (hsw ω).1,
    fun ω => (hsw ω).2.1, fun ω => ?_⟩
  · ext D'
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj.2
    · intro hD'
      have h : D' ∈ holes p (H ω) := hD'.1
      rw [← himg ω] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨j, ⟨hj, hD'⟩, rfl⟩
  · have h := measurable_holeGen (X := Ω) (p := p) (H := H) hB (φ := fun ω => ω)
      (c := fun ω => (D ω).rootCenter) (r := fun ω => (D ω).rootRadius) measurable_id hc hr
    convert h using 1
    funext ω
    rw [← hDe ω]
  · have h := (hasBallListing_holeOfRoot (X := Ω) hB (φ := fun ω => ω)
      (c := fun ω => (D ω).rootCenter) (fun ω => (D ω).rootRadius) measurable_id
      hc).measurableSet_graph
    convert h using 4 with q
    exact congrArg Hole.carrier (hDe q.1)
  · exact measurableSet_graph_clearA_diff_obstacle (Bs := fun ω => holeBalls p (H ω)) hHBl
      (hDc j) (hDr j)
  · have hb : Bornology.IsBounded (D ω).carrier :=
      (IsotropicDrift.Foundations.PatchA.isBounded_eBall _ _).subset
        (hRoots n (H ω) (hH ω) (D ω) (hD ω)).2.2.2
    exact (hsw ω).2.2 _ hb

/-- **The compact correction of a random admissible hierarchy is a measurable random field.** -/
theorem measurable_patchOut_of_hierarchy (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (n tr : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H → (tr = 0 ∨ tr = 2) →
      ∀ (D : Ω → Hole d), (∀ ω, D ω ∈ holes p (H ω)) →
      (Measurable fun ω => (D ω).rootCenter) → (Measurable fun ω => (D ω).rootRadius) →
      ∀ (c : Ω → Vec d → Mat d) (F Dv ξ : Ω → Vec d → Vec d) (v : Ω → Vec d → ℝ)
        (out : Ω → PatchOut d),
      (∀ ω, PatchCtx κ p kit n (H ω) tr (D ω) (c ω)) →
      (∀ ω, PatchData (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω)) →
      (∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω) (out ω)) →
      MeasMatField c → MeasVecField F → MeasField v → MeasVecField Dv → MeasVecField ξ →
      MeasField (fun ω x => (out ω).w x) ∧ MeasMatField (fun ω x => (out ω).P x) ∧
        HasMeasVersion volume (fun ω x => (out ω).E x) := by
  apply ForHierarchyScales.mono (patch_geometry_inputs.{u} hd)
  intro K α S hgeo Ω _ κ p kit n tr H hH hm htr D hD hc hr c F Dv ξ v out X hdata hout hcm hF
    hv hDv hξ
  obtain ⟨Dl, I, hIm, hinj, himg, hlc, hlR, hgen, hgenD, hcar, hχ, hχl, hK, hBl, hUl, hVl, hUV,
    hnest, hfin⟩ := hgeo p n tr H hH hm htr D hD hc hr
  exact measurable_patchOut hd X hdata hout hc hr hcar hcm hF hv hDv hξ hIm hinj himg hlc hlR
    hgen hgenD hχ hχl hK hBl hUl hVl hUV hnest hfin

/-- **The nonlinear correction of a random admissible hierarchy is a measurable random
field.** -/
theorem measurable_patchOut_nonlinear_of_hierarchy (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (n tr : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H → (tr = 0 ∨ tr = 2) →
      ∀ (D : Ω → Hole d), (∀ ω, D ω ∈ holes p (H ω)) →
      (Measurable fun ω => (D ω).rootCenter) → (Measurable fun ω => (D ω).rootRadius) →
      ∀ (c : Ω → Vec d → Mat d) (vv : Ω → Vec d → Vec d) (u : Ω → Vec d → ℝ)
        (Du : Ω → Vec d → Vec d) (out : Ω → PatchOut d),
      (∀ ω, PatchCtx κ p kit n (H ω) tr (D ω) (c ω)) →
      (∀ ω, VecMemLp (2 * d : ℕ) (D ω).carrier (vv ω)) →
      (∀ ω, IsDirichletSolution (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius))
        (fun x => (c ω x).transpose) (vecIndicator (D ω).carrier (fun x => u ω x • vv ω x))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) (u ω) (Du ω)) →
      (∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (fun x => u ω x • vv ω x)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (out ω)) →
      MeasMatField c → MeasVecField vv →
      (HasMeasVersion volume (fun ω =>
          (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)).indicator (u ω)) ∧
        HasMeasVersion volume (fun ω =>
          (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)).indicator (Du ω))) ∧
      MeasField (fun ω x => (out ω).w x) ∧ MeasMatField (fun ω x => (out ω).P x) ∧
        HasMeasVersion volume (fun ω x => (out ω).E x) := by
  apply ForHierarchyScales.mono (patch_geometry_inputs.{u} hd)
  intro K α S hgeo Ω _ κ p kit n tr H hH hm htr D hD hc hr c vv u Du out X hvL hsol hout hcm
    hvv
  obtain ⟨Dl, I, hIm, hinj, himg, hlc, hlR, hgen, hgenD, hcar, hχ, hχl, hK, hBl, hUl, hVl, hUV,
    hnest, hfin⟩ := hgeo p n tr H hH hm htr D hD hc hr
  exact measurable_patchOut_nonlinear hd X hvL hsol hout hc hr hcar hcm hvv hIm hinj himg hlc
    hlR hgen hgenD hχ hχl hK hBl hUl hVl hUV hnest hfin

end IsotropicDrift.Proofs.UpdateMeasPatch

end
