/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Families
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# Root balls, index sets and holes of a random hierarchy (Section 7; Section 11)

For listed random ball families the root balls of the old obstacle (`oldRoots`), the index sets
`I_z` (`annIndex`) and their parts inside a set (`annInHole`) are listed random sets.  The holes
`𝒟(ℋ)` are the images `holeOfRoot (⋃ balls) c r` of the listed set of root data `(c, r)`: a hole
is determined by the centre and radius of its root ball, which lists the holes without repetition,
with measurable root centre, root radius, root generation and carrier.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}

/-! ### Roots of the old obstacle and the index sets -/

/-- **`oldRoots`** of a random state is a listed random set (Section 11, Section 7). -/
theorem hasMeasListing_oldRoots {p : ConstructionParams d} {st : Ω → State d}
    (hO : HasMeasListing fun ω => oldBalls p (st ω).labels) :
    HasMeasListing fun ω => oldRoots p (st ω) := by
  refine hO.filter (P := fun ω β => ∀ β' ∈ oldBalls p (st ω).labels,
    β.generation < β'.generation →
      Disjoint (eBall β.center (2.4 * β.radius)) (eBall β'.center β'.radius)) ?_
  refine hO.measurableSet_forall (X := Ω × Label d) measurable_fst
    (P := fun r β' => r.2.generation < β'.generation →
      Disjoint (eBall r.2.center (2.4 * r.2.radius)) (eBall β'.center β'.radius)) ?_
  have hlt : MeasurableSet {s : (Ω × Label d) × Label d | s.1.2.generation < s.2.generation} :=
    measurableSet_lt (measurable_labelGeneration.comp measurable_fst.snd)
      (measurable_labelGeneration.comp measurable_snd)
  have hdis : MeasurableSet {s : (Ω × Label d) × Label d |
      Disjoint (eBall s.1.2.center (2.4 * s.1.2.radius)) (eBall s.2.center s.2.radius)} := by
    have h := measurableSet_eBall_inter_nonempty (Ω := (Ω × Label d) × Label d)
      (c := fun s => s.1.2.center) (r := fun s => 2.4 * s.1.2.radius) (c' := fun s => s.2.center)
      (r' := fun s => s.2.radius) (measurable_labelCenter.comp measurable_fst.snd)
      ((measurable_labelRadius.comp measurable_fst.snd).const_mul 2.4)
      (measurable_labelCenter.comp measurable_snd) (measurable_labelRadius.comp measurable_snd)
    simpa only [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      Set.compl_ofPred] using h.compl
  have heq : {s : (Ω × Label d) × Label d | s.1.2.generation < s.2.generation →
        Disjoint (eBall s.1.2.center (2.4 * s.1.2.radius)) (eBall s.2.center s.2.radius)} =
      {s : (Ω × Label d) × Label d | s.1.2.generation < s.2.generation}ᶜ ∪
        {s | Disjoint (eBall s.1.2.center (2.4 * s.1.2.radius)) (eBall s.2.center s.2.radius)} := by
    ext s
    exact imp_iff_not_or
  rw [heq]
  exact hlt.compl.union hdis

/-- The event that the closure of a random open ball lies in a random open ball. -/
theorem measurableSet_closure_eBall_subset {c w : X → Vec d} {r R : X → ℝ} (hc : Measurable c)
    (hr : Measurable r) (hw : Measurable w) (hR : Measurable R) :
    MeasurableSet {a | closure (eBall (c a) (r a)) ⊆ eBall (w a) (R a)} := by
  have h := (HasBallListing.ball hw hR).measurableSet_closedEBall_subset measurable_id hc hr
  have heq : {a | closure (eBall (c a) (r a)) ⊆ eBall (w a) (R a)} =
      {a | r a ≤ 0} ∪ {a | closedEBall (c a) (r a) ⊆ eBall (w a) (R a)} := by
    ext a
    simp only [mem_ofPred_eq, mem_union]
    rcases le_or_gt (r a) 0 with hr0 | hr0
    · simp only [eBall_eq_empty_of_nonpos _ hr0, closure_empty, empty_subset, hr0, true_or]
    · rw [closure_eBall_of_pos _ hr0]
      exact ⟨Or.inr, fun h => h.resolve_left (not_le.2 hr0)⟩
  rw [heq]
  exact (measurableSet_le hr measurable_const).union h

/-- **The index set `I_z`** of a random state (Section 11) is a listed random set. -/
theorem hasMeasListing_annIndex {p : ConstructionParams d} {st : Ω → State d}
    (hR : HasMeasListing fun ω => oldRoots p (st ω)) {S : Ω → ℝ} (hS : Measurable S)
    (z : Fin d → ℤ) : HasMeasListing fun ω => annIndex p (st ω) (S ω) z := by
  refine hR.filter (P := fun ω i => closure (eBall i.center (1.62 * i.radius)) ⊆
    eBall (latticePoint z) (4 * S ω)) ?_
  exact measurableSet_closure_eBall_subset (X := Ω × Label d)
    (measurable_labelCenter.comp measurable_snd)
    ((measurable_labelRadius.comp measurable_snd).const_mul 1.62) measurable_const
    ((hS.comp measurable_fst).const_mul 4)

/-- The part of `I_z` whose root ball lies in a random open set, here the carrier of a hole
(`annInHole`, Section 11). -/
theorem hasMeasListing_annInHole {p : ConstructionParams d} {st : Ω → State d}
    (hR : HasMeasListing fun ω => oldRoots p (st ω)) {S : Ω → ℝ} (hS : Measurable S)
    (z : Fin d → ℤ) {D : Ω → Hole d} (hD : HasBallListing fun ω => (D ω).carrier) :
    HasMeasListing fun ω => annInHole p (st ω) (S ω) z (D ω) := by
  refine (hasMeasListing_annIndex hR hS z).filter
    (P := fun ω i => eBall i.center i.radius ⊆ (D ω).carrier) ?_
  exact hD.measurableSet_eBall_subset (X := Ω × Label d) measurable_fst
    (measurable_labelCenter.comp measurable_snd) (measurable_labelRadius.comp measurable_snd)

/-! ### Holes -/

/-- The component of the open set `W` containing `c`, with root centre `c` and root radius `r`. -/
@[expose] def holeOfRoot (W : Set (Vec d)) (c : Vec d) (r : ℝ) : Hole d :=
  ⟨connectedComponentIn W c, c, r⟩

/-- Two holes of one obstacle are equal iff their root data are. -/
theorem holeOfRoot_eq_iff {W : Set (Vec d)} {c c' : Vec d} {r r' : ℝ} :
    holeOfRoot W c r = holeOfRoot W c' r' ↔ c = c' ∧ r = r' := by
  constructor
  · intro h
    exact ⟨congrArg Hole.rootCenter h, congrArg Hole.rootRadius h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The centres and radii of the root balls of a family of labelled balls. -/
@[expose] def rootData (Bs : Set (LBall d)) : Set (Vec d × ℝ) :=
  (fun B : LBall d => (B.center, B.radius)) '' {B ∈ Bs | IsRootBall Bs B}

/-- The rooted components of a family of balls of positive radius are the holes of its root
data. -/
theorem rootedComponents_eq_image {Bs : Set (LBall d)} (hpos : ∀ B ∈ Bs, 0 < B.radius) :
    rootedComponents Bs =
      (fun q : Vec d × ℝ => holeOfRoot (ballsUnion Bs) q.1 q.2) '' rootData Bs := by
  have hmem : ∀ R ∈ Bs, R.center ∈ R.ball := fun R hR => by
    change vecEuclideanNorm (R.center - R.center) < R.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hpos R hR
  have hsub : ∀ R ∈ Bs, R.ball ⊆ ballsUnion Bs := fun R hR =>
    subset_biUnion_of_mem (u := LBall.ball) hR
  have hcomp : ∀ R ∈ Bs, R.ball ⊆ connectedComponentIn (ballsUnion Bs) R.center := fun R hR =>
    (Foundations.ConstitutiveCore.isPreconnected_eBall R.center
      (hpos R hR)).subset_connectedComponentIn (hmem R hR) (hsub R hR)
  ext D
  constructor
  · rintro ⟨⟨y, hy, hD⟩, R, ⟨hR, hroot, hRD⟩, hc, hr⟩
    refine ⟨(R.center, R.radius), ⟨R, ⟨hR, hroot⟩, rfl⟩, ?_⟩
    obtain ⟨C, c, r⟩ := D
    simp only at hD hc hr hRD
    subst hc hr
    have h : R.center ∈ connectedComponentIn (ballsUnion Bs) y := hD ▸ hRD (hmem R hR)
    have he := connectedComponentIn_eq h
    change Hole.mk (connectedComponentIn (ballsUnion Bs) R.center) R.center R.radius = _
    rw [← he, hD]
  · rintro ⟨_, ⟨R, ⟨hR, hroot⟩, rfl⟩, rfl⟩
    exact ⟨⟨R.center, hsub R hR (hmem R hR), rfl⟩, R, ⟨hR, hroot, hcomp R hR⟩, rfl, rfl⟩

/-- The root balls of a listed family are listed. -/
theorem hasMeasListing_rootBalls {Bs : Ω → Set (LBall d)} (hB : HasMeasListing Bs) :
    HasMeasListing fun ω => {B ∈ Bs ω | IsRootBall (Bs ω) B} := by
  refine hB.filter (P := fun ω B => IsRootBall (Bs ω) B) ?_
  have hheq : {s : Ω × LBall d | IsRootBall (Bs s.1) s.2} =
      {s : Ω × LBall d | ∀ B' ∈ Bs s.1, s.2.label.generation < B'.label.generation →
        ¬ (eBall s.2.center (2.4 * s.2.radius) ∩ eBall B'.center B'.radius).Nonempty} := by
    ext s
    simp only [mem_ofPred_eq, IsRootBall, higherUnion, ballsUnion, inter_iUnion, iUnion_eq_empty,
      and_imp, not_nonempty_iff_eq_empty]
    rfl
  rw [hheq]
  refine hB.measurableSet_forall (X := Ω × LBall d) measurable_fst
    (P := fun s B' => s.2.label.generation < B'.label.generation →
      ¬ (eBall s.2.center (2.4 * s.2.radius) ∩ eBall B'.center B'.radius).Nonempty) ?_
  have hlt : MeasurableSet {s : (Ω × LBall d) × LBall d |
      s.1.2.label.generation < s.2.label.generation} :=
    measurableSet_lt
      (measurable_labelGeneration.comp (measurable_lballLabel.comp measurable_fst.snd))
      (measurable_labelGeneration.comp (measurable_lballLabel.comp measurable_snd))
  have hne := measurableSet_eBall_inter_nonempty (Ω := (Ω × LBall d) × LBall d)
    (c := fun s => s.1.2.center) (r := fun s => 2.4 * s.1.2.radius) (c' := fun s => s.2.center)
    (r' := fun s => s.2.radius) (measurable_lballCenter.comp measurable_fst.snd)
    ((measurable_lballRadius.comp measurable_fst.snd).const_mul 2.4)
    (measurable_lballCenter.comp measurable_snd) (measurable_lballRadius.comp measurable_snd)
  have heq : {s : (Ω × LBall d) × LBall d | s.1.2.label.generation < s.2.label.generation →
        ¬ (eBall s.1.2.center (2.4 * s.1.2.radius) ∩ eBall s.2.center s.2.radius).Nonempty} =
      {s : (Ω × LBall d) × LBall d | s.1.2.label.generation < s.2.label.generation}ᶜ ∪
        {s | (eBall s.1.2.center (2.4 * s.1.2.radius) ∩
          eBall s.2.center s.2.radius).Nonempty}ᶜ := by
    ext s
    exact imp_iff_not_or
  rw [heq]
  exact hlt.compl.union hne.compl

/-- The root data of a listed family are listed. -/
theorem hasMeasListing_rootData {Bs : Ω → Set (LBall d)} (hB : HasMeasListing Bs) :
    HasMeasListing fun ω => rootData (Bs ω) :=
  (hasMeasListing_rootBalls hB).image (g := fun B : LBall d => (B.center, B.radius))
    (measurable_lballCenter.prodMk measurable_lballRadius)

/-- The carrier of a random hole of a listed family is a listed random open set. -/
theorem hasBallListing_holeOfRoot {Bs : Ω → Set (LBall d)} (hB : HasMeasListing Bs)
    {φ : X → Ω} {c : X → Vec d} (r : X → ℝ) (hφ : Measurable φ) (hc : Measurable c) :
    HasBallListing fun a => (holeOfRoot (ballsUnion (Bs (φ a))) (c a) (r a)).carrier :=
  ((hasBallListing_ballsUnion hB).comp hφ).component hc

/-- The root generations of a random hole have measurable membership events. -/
theorem measurableSet_hasRootGeneration {Bs : Ω → Set (LBall d)} (hB : HasMeasListing Bs)
    {φ : X → Ω} {c : X → Vec d} {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c)
    (hr : Measurable r) (k : ℕ) :
    MeasurableSet {a | HasRootGeneration (Bs (φ a))
      (holeOfRoot (ballsUnion (Bs (φ a))) (c a) (r a)) k} := by
  have hroot := hasMeasListing_rootBalls hB
  have heq : {a | HasRootGeneration (Bs (φ a))
        (holeOfRoot (ballsUnion (Bs (φ a))) (c a) (r a)) k} =
      {a | ∃ R ∈ {B ∈ Bs (φ a) | IsRootBall (Bs (φ a)) B},
        eBall R.center R.radius ⊆ connectedComponentIn (ballsUnion (Bs (φ a))) (c a) ∧
          c a = R.center ∧ r a = R.radius ∧ R.label.generation = k} := by
    ext a
    constructor
    · rintro ⟨R, ⟨hR, hroot, hsub⟩, h1, h2, h3⟩
      exact ⟨R, ⟨hR, hroot⟩, hsub, h1, h2, h3⟩
    · rintro ⟨R, ⟨hR, hroot⟩, hsub, h1, h2, h3⟩
      exact ⟨R, ⟨hR, hroot, hsub⟩, h1, h2, h3⟩
  rw [heq]
  refine hroot.measurableSet_exists hφ (P := fun a R =>
    eBall R.center R.radius ⊆ connectedComponentIn (ballsUnion (Bs (φ a))) (c a) ∧
      c a = R.center ∧ r a = R.radius ∧ R.label.generation = k) ?_
  have hcomp := hasBallListing_holeOfRoot hB r hφ hc
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact hcomp.measurableSet_eBall_subset (X := X × LBall d) measurable_fst
      (measurable_lballCenter.comp measurable_snd) (measurable_lballRadius.comp measurable_snd)
  · exact measurableSet_eq_fun (hc.comp measurable_fst)
      (measurable_lballCenter.comp measurable_snd)
  · exact measurableSet_eq_fun (hr.comp measurable_fst)
      (measurable_lballRadius.comp measurable_snd)
  · exact (measurable_labelGeneration.comp (measurable_lballLabel.comp measurable_snd))
      (measurableSet_singleton k)

/-- **The root generation** of a random hole is measurable (Section 7). -/
theorem measurable_holeGen {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω))) {φ : X → Ω}
    {c : X → Vec d} {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hr : Measurable r) :
    Measurable fun a => holeGen p (H (φ a))
      (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a)) := by
  unfold holeGen holeRootGen
  exact measurable_sInf_nat fun k => measurableSet_hasRootGeneration hB hφ hc hr k

/-- The holes of a hierarchy whose retained balls have positive radius are the holes of the root
data. -/
theorem holes_eq_image {p : ConstructionParams d} {H : Set (Label d)}
    (hpos : ∀ B ∈ obstacleBalls 2.50 (holeList H), 0 < B.radius) :
    holes p H = (fun q : Vec d × ℝ =>
        holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList H))) q.1 q.2) ''
      rootData (obstacleBalls 2.50 (holeList H)) :=
  rootedComponents_eq_image hpos

/-- **A measurable listing of the holes** of a random hierarchy: root centres, root radii and
membership events are measurable, the holes `D_j ω`, `j ∈ S ω`, are pairwise distinct and are all
the holes, every `D_j` has a listed carrier (hence a measurable graph) and a measurable root
generation.  The first clause writes each listed hole as `holeOfRoot` of its own root data, the form
in which the cut-off lemmas take a hole. -/
theorem exists_hole_listing {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) :
    ∃ (D : ℕ → Ω → Hole d) (S : Ω → Set ℕ),
      (∀ j ω, D j ω = holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H ω))))
        (D j ω).rootCenter (D j ω).rootRadius) ∧
      (∀ j, Measurable fun ω => (D j ω).rootCenter) ∧
      (∀ j, Measurable fun ω => (D j ω).rootRadius) ∧
      (∀ j, Measurable fun ω => holeGen p (H ω) (D j ω)) ∧
      (∀ j, HasBallListing fun ω => (D j ω).carrier) ∧
      (∀ j, MeasurableSet {q : Ω × Vec d | q.2 ∈ (D j q.1).carrier}) ∧
      (∀ j, MeasurableSet {ω | j ∈ S ω}) ∧
      (∀ ω, InjOn (fun j => D j ω) (S ω)) ∧
      (∀ ω, (fun j => D j ω) '' S ω = holes p (H ω)) := by
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hasMeasListing_rootData hB
  have hcar : ∀ j, HasBallListing fun ω => (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H ω)))) (ℓ j ω).1 (ℓ j ω).2).carrier :=
    fun j => hasBallListing_holeOfRoot hB (fun ω => (ℓ j ω).2) measurable_id (hℓ j).fst
  refine ⟨fun j ω => holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H ω)))) (ℓ j ω).1
    (ℓ j ω).2, S, fun _ _ => rfl, fun j => (hℓ j).fst, fun j => (hℓ j).snd,
    fun j => measurable_holeGen hB measurable_id (hℓ j).fst (hℓ j).snd, hcar,
    fun j => (hcar j).measurableSet_graph, hS, fun ω i hi j hj h => ?_, fun ω => ?_⟩
  · have h' := holeOfRoot_eq_iff.1 h
    exact hinj ω hi hj (Prod.ext h'.1 h'.2)
  · have h : (fun i => ℓ i ω) '' S ω = rootData (obstacleBalls 2.50 (holeList (H ω))) := himg ω
    rw [holes_eq_image (p := p) (hpos ω), ← h, image_image]

/-- **The union of the holes** `⋃ 𝒟_n` is a listed random open set. -/
theorem hasBallListing_holeUnion {p : ConstructionParams d} {st : Ω → State d}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (st ω).labels))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (st ω).labels), 0 < B.radius) :
    HasBallListing fun ω => holeUnion p (st ω) := by
  have h : HasBallListing fun s : Ω × (Vec d × ℝ) => (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (st s.1).labels))) s.2.1 s.2.2).carrier :=
    hasBallListing_holeOfRoot (X := Ω × (Vec d × ℝ)) hB (fun s => s.2.2) measurable_fst
      measurable_snd.fst
  have h' := HasBallListing.biUnion (hasMeasListing_rootData hB) h
  have heq : (fun ω => holeUnion p (st ω)) = fun ω =>
      ⋃ q ∈ rootData (obstacleBalls 2.50 (holeList (st ω).labels)),
        (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (st ω).labels))) q.1 q.2).carrier := by
    funext ω
    unfold holeUnion
    rw [holes_eq_image (p := p) (hpos ω), biUnion_image]
  rw [heq]
  exact h'

/-- A sum or product over the holes satisfying a condition is measurable, if the condition and the
term are measurable along every measurable choice of root data. -/
theorem measurable_finprod_holes {M : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] [MeasurableSingletonClass M] {p : ConstructionParams d}
    {H : Ω → Set (Label d)} (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    (hφ : Measurable φ) {g : X → Hole d → M}
    (hg : Measurable fun s : X × (Vec d × ℝ) => g s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)) :
    Measurable fun a => ∏ᶠ D ∈ holes p (H (φ a)), g a D := by
  have heq : (fun a => ∏ᶠ D ∈ holes p (H (φ a)), g a D) = fun a =>
      ∏ᶠ q ∈ rootData (obstacleBalls 2.50 (holeList (H (φ a)))),
        g a (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) q.1 q.2) := by
    funext a
    rw [holes_eq_image (p := p) (hpos (φ a)), finprod_mem_image]
    intro q _ q' _ h
    have h' := holeOfRoot_eq_iff.1 h
    exact Prod.ext h'.1 h'.2
  rw [heq]
  exact (hasMeasListing_rootData hB).measurable_finprod hφ hg

/-- The additive form of `measurable_finprod_holes`. -/
theorem measurable_finsum_holes {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] [MeasurableSingletonClass M] {p : ConstructionParams d}
    {H : Ω → Set (Label d)} (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    (hφ : Measurable φ) {g : X → Hole d → M}
    (hg : Measurable fun s : X × (Vec d × ℝ) => g s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)) :
    Measurable fun a => ∑ᶠ D ∈ holes p (H (φ a)), g a D := by
  have heq : (fun a => ∑ᶠ D ∈ holes p (H (φ a)), g a D) = fun a =>
      ∑ᶠ q ∈ rootData (obstacleBalls 2.50 (holeList (H (φ a)))),
        g a (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) q.1 q.2) := by
    funext a
    rw [holes_eq_image (p := p) (hpos (φ a)), finsum_mem_image]
    intro q _ q' _ h
    have h' := holeOfRoot_eq_iff.1 h
    exact Prod.ext h'.1 h'.2
  rw [heq]
  exact (hasMeasListing_rootData hB).measurable_finsum hφ hg

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
