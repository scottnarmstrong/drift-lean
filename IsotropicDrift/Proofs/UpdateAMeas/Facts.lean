/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
public import IsotropicDrift.Proofs.UpdateMeasGeometry.OpenSets
public import IsotropicDrift.Proofs.UpdateMeasStep.Listing
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Scales
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateMeasGeometry.Assembly
import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta
import IsotropicDrift.Proofs.UpdateMeasStep.TrialCoeff

/-!
# The measurable facts about one stage read by the measurability of the update (Section 11)

`UamData`: the standing facts and the measurable data of stage `n` along an abstract parameter
`ω ∈ Ω` (realization, state, reference scalar, mask).  `UamGeom`: the conclusions of the geometry
lemmas (listings, cutoffs, graphs) for the labels of the state; `uam_geom` proves it at all large
scales from admissibility and the measurability of the labels.  Both are records of *conclusions*,
which `Run.lean` establishes for a run.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasGeometry PDE

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The standing facts and the measurable data of stage `n` along a parameter. -/
structure UamData (p : ConstructionParams d) (n : ℕ) (rl : Ω → Realization d)
    (st : Ω → State d) (Pm : Ω → Set (Vec d)) (sg : Ω → ℝ) : Prop where
  real : ∀ ω, InRealizationSpace p.Lam (rl ω)
  one_le_lam : 1 ≤ p.Lam
  lam_le : p.Lam ≤ 1 + p.K.c0
  sg_meas : Measurable sg
  sg_near : ∀ ω, |sg ω - 1| ≤ 2 * p.K.cEff
  adm : ∀ ω, IsAdmissibleHierarchy p.S n (st ω).labels
  rep : ∀ ω, (st ω).fields.IsRepresentative
  pos : ∀ ω x, 0 < (st ω).fields.rho x
  skew : ∀ ω x, ((st ω).fields.h x).transpose = -(st ω).fields.h x
  off : ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n (st ω).labels → ∀ ξ : Vec d,
    vecEuclideanNorm (matVecMul ((st ω).fields.h x) ξ) ≤
      (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |(st ω).fields.rho x - 1|) *
        vecEuclideanNorm ξ
  labels : Measurable[_, configSigma (Label d)] fun ω => (st ω).labels
  rho : MeasField fun ω x => (st ω).fields.rho x
  h : MeasMatField fun ω x => (st ω).fields.h x
  coeff : MeasMatField fun ω x => (st ω).coeff (rl ω) x
  res : MeasVecField fun ω x => (st ω).residual (rl ω) (p.S.m n) x
  a : MeasMatField fun ω x => (rl ω).a x
  b0 : MeasVecField fun ω x => (rl ω).b (p.S.m n) x
  mask_open : ∀ ω, IsOpen (Pm ω)
  mask_graph : MeasurableSet {q : Ω × Vec d | q.2 ∈ Pm q.1}

/-- A measurable listing `(D_j, J)` of the holes of stage `n`: root data, root generations,
listed carriers and jointly measurable cutoffs. -/
structure UamHoles (p : ConstructionParams d) (st : Ω → State d) (D : ℕ → Ω → Hole d)
    (J : Ω → Set ℕ) : Prop where
  center : ∀ j, Measurable fun ω => (D j ω).rootCenter
  radius : ∀ j, Measurable fun ω => (D j ω).rootRadius
  gen : ∀ j, Measurable fun ω => holeGen p (st ω).labels (D j ω)
  carrier : ∀ j, HasBallListing fun ω => (D j ω).carrier
  cutoff : ∀ j, Measurable fun q : Ω × Vec d => holeCutoff p (st q.1).labels (D j q.1) q.2
  listing : Proofs.UpdateMeasStep.IsListing D J (fun ω => holes p (st ω).labels)

/-- The measurable geometry of the labels of stage `n`. -/
structure UamGeom (p : ConstructionParams d) (n : ℕ) (st : Ω → State d) : Prop where
  oldBalls : HasMeasListing fun ω => Construction.oldBalls p (st ω).labels
  holeBalls : HasMeasListing fun ω => Construction.holeBalls p (st ω).labels
  dilated : ∀ i : Fin 8, HasMeasListing fun ω => dilatedBalls p n (st ω).labels i
  oldRoots : HasMeasListing fun ω => Construction.oldRoots p (st ω)
  annIndex : ∀ (s : ℝ) (z : Fin d → ℤ), HasMeasListing fun ω => annIndex p (st ω) s z
  holes : ∃ (D : ℕ → Ω → Hole d) (J : Ω → Set ℕ), UamHoles p st D J
  eta : ∀ (s : ℝ) (z : Fin d → ℤ), Measurable fun q : Ω × Vec d => etaPart (st q.1) s z q.2
  lam : ∀ i : Ω → Label d, Measurable i →
    Measurable fun q : Ω × Vec d => lamAnn p (st q.1) (i q.1) q.2
  pi : Measurable fun q : Ω × Vec d => piAnn p (st q.1) q.2
  holeUnion : MeasurableSet {q : Ω × Vec d | q.2 ∈ Construction.holeUnion p (st q.1)}
  vext : MeasurableSet {q : Ω × Vec d | q.2 ∈ Vext p (st q.1).labels}

/-- **The geometry of every measurable family of admissible hierarchies is measurable**, at all
large scales. -/
theorem uam_geom (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ) (st : Ω → State d),
      (∀ ω, IsAdmissibleHierarchy S n (st ω).labels) →
      Measurable[_, configSigma (Label d)] (fun ω => (st ω).labels) →
      UamGeom p n st := by
  refine (ForHierarchyScales.and (updateGeometry_listings hd)
    (ForHierarchyScales.and (updateGeometry_holes hd)
      (ForHierarchyScales.and (updateGeometry_cutoffs hd) (updateGeometry_graphs hd)))).mono ?_
  intro K α S ⟨hL, hH, hC, hG⟩ Ω _ p n st hadm hlab
  obtain ⟨-, hold, hhole, -, -, hroots, hdil, -, hann⟩ := hL p n st hadm hlab
  obtain ⟨D, J, hD, hc, hr, hgen, hcar, -, hJ, hinj, himg⟩ :=
    hH p n (fun ω => (st ω).labels) hadm hlab
  obtain ⟨heta, hlam, hpi, hcut⟩ := hC p n st hadm hlab
  obtain ⟨hU, -, -, hV, -⟩ := hG p n st hadm hlab
  refine
    { oldBalls := hold
      holeBalls := hhole
      dilated := hdil
      oldRoots := hroots
      annIndex := fun s z => hann (fun _ => s) measurable_const z
      holes := ⟨D, J, ⟨hc, hr, hgen, hcar, fun j => ?_, ⟨hJ, hinj, himg⟩⟩⟩
      eta := heta
      lam := fun i hi => (hlam i hi).2
      pi := hpi
      holeUnion := hU
      vext := hV }
  have h := hcut (fun ω => (D j ω).rootCenter) (fun ω => (D j ω).rootRadius) (hc j) (hr j)
  have he : (fun q : Ω × Vec d => holeCutoff p (st q.1).labels (D j q.1) q.2) =
      fun q : Ω × Vec d => holeCutoff p (st q.1).labels
        (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (st q.1).labels)))
          (D j q.1).rootCenter (D j q.1).rootRadius) q.2 := by
    funext q
    rw [← hD j q.1]
  rw [he]
  exact h

variable {p : ConstructionParams d} {n : ℕ} {rl : Ω → Realization d} {st : Ω → State d}
  {Pm : Ω → Set (Vec d)} {sg : Ω → ℝ} {κ : KitConstants d} {kit : Kit d}

namespace UamData

variable (M : UamData p n rl st Pm sg)

include M

theorem sg_pos (ω : Ω) : 0 < sg ω := by
  have := p.K.cEff_le
  linarith only [(abs_le.mp (M.sg_near ω)).1, this]

theorem rho_cont (ω : Ω) : Continuous (st ω).fields.rho := (M.rep ω).1

/-- The trial coefficient is a measurable random matrix field. -/
theorem meas_trialCoeff :
    MeasMatField fun ω x => Construction.trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x :=
  Proofs.UpdateMeasStep.measMatField_trialCoeff M.sg_meas M.mask_graph M.coeff

/-- The graph of the complement of `𝒫_n^- ∪ ⋃𝒟_n`. -/
theorem cut_graph (G : UamGeom p n st) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ (Pm q.1 ∪ holeUnion p (st q.1))ᶜ} :=
  (M.mask_graph.union G.holeUnion).compl

/-- `η_z` vanishes off `B_{2S}(z)` (Section 11). -/
theorem eta_support (F : SubLocScales κ p kit) (ν : ℕ) (ω : Ω) (z : Fin d → ℤ) (x : Vec d)
    (hx : x ∉ eBall (latticePoint z) (2 * substepScale p n (ν + 1))) :
    etaPart (st ω) (substepScale p n (ν + 1)) z x = 0 := by
  have G := F.geom n (st ω) (M.adm ω)
  refine G.eta_eq_zero ν z fun h => hx (Proofs.UpdateMeasStep.eBall_subset_eBall ?_ h)
  have := G.scale_pos ν
  linarith only [this]

/-- The root radius of a component of `I_z` is positive. -/
theorem ann_radius (F : SubLocScales κ p kit) {s : ℝ} (ω : Ω) (z : Fin d → ℤ) {i : Label d}
    (hi : i ∈ annIndex p (st ω) s z) : 0 < i.radius :=
  ((F.geom n (st ω) (M.adm ω)).root i hi.1).1

/-- `λ_i` vanishes off `B_{1.39 b_i}` for `i ∈ I_z` (Section 11). -/
theorem lam_support (F : SubLocScales κ p kit) {s : ℝ} (ω : Ω) (z : Fin d → ℤ) {i : Label d}
    (hi : i ∈ annIndex p (st ω) s z) (x : Vec d)
    (hx : x ∉ eBall i.center (1.39 * i.radius)) : lamAnn p (st ω) i x = 0 := by
  obtain ⟨-, -, hs⟩ := (F.geom n (st ω) (M.adm ω)).root i hi.1
  have h0 : annularRamp p (st ω) i x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => hx (hs hm)
  rw [lamAnn, h0, zero_mul]

end UamData

end IsotropicDrift.Proofs.UpdateAMeas

end
