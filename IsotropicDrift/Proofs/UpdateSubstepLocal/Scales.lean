/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Proofs.RecordsLocal.LocalScales
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
public import IsotropicDrift.Proofs.UpdateNonlinear.Clauses
import IsotropicDrift.Proofs.UpdateNonlinear.Main
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.PatchBForall.Main
import IsotropicDrift.Proofs.RecordsLocalFields.Enlargement
import IsotropicDrift.Proofs.UpdateLifts.TrialLiftDomain
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# The library facts used by the locality of `d.update` (Section 11)

`SubLocScales κ p kit` gathers the deterministic consequences of the standing assumptions which
are read by the locality of the substeps and of the output of the update, and
`forConstructionsK_subLocScales` shows that they hold under the common prefix of the run
statements.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations.PatchA

variable {d : ℕ}

/-- The uniqueness clause of `l.patch`(b) at one set of parameters, with floor constant `C`. -/
@[expose] def SubLocNlUnique (p : ConstructionParams d) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
    ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p C n H tr D a ρ Dρ h Dh →
    ∀ vv : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
    ∀ (u u' : PDE.Vec d → ℝ) (Du Du' : PDE.Vec d → PDE.Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du →
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u' Du' →
      u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u ∧
        Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du

/-- **The facts read by the locality of the update** at one set of parameters and one kit. -/
structure SubLocScales (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) : Prop where
  base : RecLocScales p
  spec : KitSpec κ p kit
  standing : κ.Standing p
  geom : ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels → UpdResGeom p n st
  holeRoots : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holeSet H,
    (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
      HasRootGeneration (obstacleBalls 2.50 (holeList H)) D β.generation) ∧
    D.rootRadius ≤ p.S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius)
  holeGen_unique : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ D ∈ holeSet H, ∀ k, HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k →
      k = holeGen p H D
  rootRadius : ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels →
    ∀ i ∈ oldRoots p st, 0 < i.radius ∧ i.generation ≤ n ∧ i.radius ≤ p.S.r n
  rootDil : ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels →
    oldRoots p st ⊆ (fun β : Label d => ⟨β.center, 2.50 * β.radius, β.generation⟩) '' st.labels
  etaContinuous : ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels →
    ∀ (ν : ℕ) (z : Fin d → ℤ), Continuous (etaPart st (substepScale p n (ν + 1)) z)
  patchGeom : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) → PatchGeom κ p n H tr D
  patchCtx : ∀ C : ℝ, 1 ≤ C → ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
    ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p C n H tr D a ρ Dρ h Dh → PatchCtx κ p kit n H tr D (gaugedCoeff a ρ h)
  liftDomain : ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (PDE.Vec d)) (st : State d)
    (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
    IsAdmissibleHierarchy p.S n st.labels →
    InRealizationSpace p.Lam ω → 1 ≤ p.Lam → |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
    st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
    (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
    (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
      PDE.HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
    (∀ Kc : Set (PDE.Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f ν)) →
    IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
      (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
    (∀ Kc : Set (PDE.Vec d), IsCompact Kc →
      Kc ⊆ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      VecMemLp (2 * d : ℕ) Kc (dat.dphi ν z)) →
    ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun y => PDE.vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)) ∧
      ∫ x in clearA i.center i.radius \ obstacleSet (oldBalls p st.labels),
        PDE.vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x) = 0
  enlargement : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S (n + 1) H →
    ∀ H' : Set (Label d), IsAdmissibleHierarchy p.S (n + 1) H' →
    10000 * p.S.r n ≤ p.S.r (n + 1) → ∀ E : Set (PDE.Vec d),
    (∀ z ∈ E, ∀ β : Label d, PDE.vecEuclideanNorm (β.center - z) ≤ 0.45 * p.S.r (n + 1) →
      (β ∈ H ↔ β ∈ H')) →
    ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i)
  patchA : ∃ C : ℝ, 1 ≤ C ∧ PatchAUsed p kit C
  nlUnique : ∃ C : ℝ, 1 ≤ C ∧ SubLocNlUnique p C

/-- The facts of the locality of the update hold under the common prefix of the run statements. -/
theorem forConstructionsK_subLocScales (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ _ _ =>
      1 ≤ p.Lam ∧ p.Lam ≤ 1 + p.K.c0 ∧ ∃ κ : KitConstants d, SubLocScales κ p kit := by
  intro κ
  have hbase : ForConstructionsK (d := d) fun p _ _ _ _ _ => RecLocScales p :=
    forConstructionsK_of_recLocScales hd fun _ hs _ _ _ _ _ => hs
  have hbase := hbase κ
  obtain ⟨Ca, hCa, hpa⟩ := BAt.patchA_used hd κ
  obtain ⟨Cb, hCb, hpb⟩ := patch_b_forall hd κ
  have hpb : BAt d _ := hpb
  have h1 := BAt.of_hierarchy (harnack_kit_standing hd κ)
  have h2 := BAt.of_hierarchy (updRes_geometry hd)
  have h3 := BAt.of_hierarchy (hole_roots hd)
  have h4 := BAt.of_hierarchy (update_partition_scale_margins hd)
  have h5 := BAt.of_hierarchy (Foundations.PatchA.patch_geom hd κ)
  have h6 := BAt.of_hierarchy (Foundations.PatchA.patch_ctx hd κ)
  have h7 := BAt.of_hierarchy (trial_lift_domain hd)
  have h8 := BAt.of_hierarchy (oldRoots_subset_dilated_nominal hd)
  have h9 := BAt.of_hierarchy (etaPart_eucLip hd)
  have h10 := BAt.of_hierarchy (holeGen_spec hd)
  have henl : BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S (n + 1) H →
      ∀ H' : Set (Label d), IsAdmissibleHierarchy p.S (n + 1) H' →
      10000 * p.S.r n ≤ p.S.r (n + 1) → ∀ E : Set (PDE.Vec d),
      (∀ z ∈ E, ∀ β : Label d, PDE.vecEuclideanNorm (β.center - z) ≤ 0.45 * p.S.r (n + 1) →
        (β ∈ H ↔ β ∈ H')) →
      ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i) :=
    reclocF_enlargement_local hd
  have heta := (BAt.eta (d := d)).and BAt.alpha
  have hall : BAt d _ :=
    ((((((((((((hpa.and hpb).and h1).and h2).and h3).and h4).and h5).and h6).and h7).and
      h8).and h9).and h10).and henl).and heta
  unfold BAt EventuallyDim EventuallyScales at hall
  unfold EventuallyDim EventuallyScales at hbase ⊢
  filter_upwards [hall, hbase] with γA hall hbase
  filter_upwards [hall, hbase] with cEff hall hbase
  filter_upwards [hall, hbase] with rSep hall hbase
  filter_upwards [hall, hbase] with cShell hall hbase
  filter_upwards [hall, hbase] with cB hall hbase
  filter_upwards [hall, hbase] with cCap hall hbase
  filter_upwards [hall, hbase] with cDep hall hbase
  filter_upwards [hall, hbase] with c0 hall hbase
  intro K k1 k2 k3 k4 k5 E k6 k7 k8 α hα hαd
  filter_upwards [hall K k1 k2 k3 k4 k5 E k6 k7 k8 α hα hαd,
    hbase K k1 k2 k3 k4 k5 E k6 k7 k8 α hα hαd] with m hall hbase
  filter_upwards [hall, hbase] with η hall hbase
  intro S hm Lam hLam hLamη Ω _ P _ a bs e1 e2 e3 e4 e5 kit hkit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa, hpb⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, henl⟩,
    ⟨heta, -⟩⟩ := hall S hm
  have hbase := hbase S hm Lam hLam hLamη Ω P a bs e1 e2 e3 e4 e5 kit hkit
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [heta.2])
  refine ⟨hLam, hΛ, κ, ?_⟩
  refine
    { base := hbase
      spec := hkit
      standing := h1 E η Lam
      geom := fun n st hH => h2 E η Lam n st hH
      holeRoots := fun n H hH D hD => h3 n H hH D hD
      holeGen_unique := fun n H hH D hD k hk => (h10 n H hH D hD).2 k hk
      rootRadius := fun n st hH i hi => (h4 E η Lam n st hH 0).2.2.2 i hi
      rootDil := fun n st hH => h8 n st hH _
      etaContinuous := fun n st hH ν z => by
        obtain ⟨hs, hr, hcap, -⟩ := h4 E η Lam n st hH ν
        obtain ⟨L, hL0, hLz⟩ := h9 n st _ hH hs hr hcap
        exact (hLz z).continuous hL0
      patchGeom := fun n H hH D hD tr htr => h5 E η Lam n H hH D hD tr htr
      patchCtx := fun C hC n H hH D hD tr htr a' ρ Dρ h Dh hp =>
        h6 E η Lam C hC n H hH D hD tr htr kit hkit a' ρ Dρ h Dh hp
      liftDomain := fun dat n σ Pm st ω ν z hH hω hΛ1 hσ hPm hrep hρ hsk hdl hf hsol hdφ =>
        h7 E η Lam dat n σ Pm st ω ν z hH hω hΛ1 hσ hPm hrep hρ hsk hdl hf hsol hdφ
      enlargement := henl Lam hLam hLamη
      patchA := ⟨Ca, hCa, hpa Lam hLam hLamη kit hkit⟩
      nlUnique := ⟨Cb, hCb, ?_⟩ }
  intro n H hH D tr hD htr a' ρ Dρ h Dh hp vv hvv hκ u u' Du Du' hu hu'
  exact ((hpb Lam hLam hLamη kit hkit n H hH D tr hD htr a' ρ Dρ h Dh hp vv hvv hκ).2.1)
    u u' Du Du' hu hu'

end IsotropicDrift.Construction

end
