/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Holes

/-!
# The random sets of `d.update` have measurable graphs (Section 11)

The obstacles, `V_ext`, the removed set `𝒰_n`, the sets `𝒲_i` and the active union `V_A` of
`l.patch` have measurable graphs, as soon as the underlying families of balls are listed.  All of
them but `V_ext` and the closed obstacles are listed random open sets, so that their components and
the containment events are measurable too (`HasBallListing`).
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}

/-! ### Identities between ball families and their unions -/

/-- The union of the balls of the labels of a family of labelled balls is its union. -/
theorem ballsSet_image_toLabel (Bs : Set (LBall d)) :
    ballsSet (LBall.toLabel '' Bs) = ballsUnion Bs := by
  unfold ballsSet ballsUnion
  rw [biUnion_image]
  rfl

theorem ballsSet_oldBalls (p : ConstructionParams d) (H : Set (Label d)) :
    ballsSet (oldBalls p H) = oldObstacle p H :=
  ballsSet_image_toLabel _

theorem ballsSet_holeBalls (p : ConstructionParams d) (H : Set (Label d)) :
    ballsSet (holeBalls p H) = ballsUnion (obstacleBalls 2.50 (holeList H)) :=
  ballsSet_image_toLabel _

theorem ballsSet_dilatedBalls (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    ballsSet (dilatedBalls p n H i) = wSet n H i :=
  ballsSet_image_toLabel _

/-! ### Listed open sets -/

/-- **The old obstacle** `𝒦(ℋ)`. -/
theorem hasBallListing_oldObstacle {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hO : HasMeasListing fun ω => oldBalls p (H ω)) :
    HasBallListing fun ω => oldObstacle p (H ω) := by
  simpa only [ballsSet_oldBalls] using hasBallListing_ballsSet hO

/-- **The set `𝒲_i`** of the dilated balls (`dilatedSet`). -/
theorem hasBallListing_dilatedSet {p : ConstructionParams d} {n : ℕ} {H : Ω → Set (Label d)}
    {i : Fin 8} (hW : HasMeasListing fun ω => dilatedBalls p n (H ω) i) :
    HasBallListing fun ω => dilatedSet p n (H ω) i :=
  hasBallListing_ballsSet hW

/-- **The increasing removed set `𝒰_n`.** -/
theorem hasBallListing_removedSet {p : ConstructionParams d} {n : ℕ} {H : Ω → Set (Label d)}
    (hU : HasMeasListing fun ω => removedBalls (H ω) n) :
    HasBallListing fun ω => removedSet p n (H ω) :=
  hasBallListing_ballsUnion hU

/-! ### Graphs -/

theorem measurableSet_graph_ballsSet {Bs : Ω → Set (Label d)} (h : HasMeasListing Bs) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ ballsSet (Bs q.1)} :=
  (hasBallListing_ballsSet h).measurableSet_graph

/-- **The graph of a closed obstacle** `K = closure (⋃ balls)`. -/
theorem measurableSet_graph_obstacleSet {Bs : Ω → Set (Label d)} (h : HasMeasListing Bs) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ obstacleSet (Bs q.1)} :=
  (hasBallListing_ballsSet h).measurableSet_graph_closure

/-- **The graph of `V_ext`.** -/
theorem measurableSet_graph_Vext {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hO : HasMeasListing fun ω => oldBalls p (H ω)) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ Vext p (H q.1)} :=
  (hasBallListing_oldObstacle hO).measurableSet_graph_closure.compl

/-- **The graph of `⋃ 𝒟_n`.** -/
theorem measurableSet_graph_holeUnion {p : ConstructionParams d} {st : Ω → State d}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (st ω).labels))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (st ω).labels), 0 < B.radius) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ holeUnion p (st q.1)} :=
  (hasBallListing_holeUnion hB hpos).measurableSet_graph

/-- **The graph of the removed set `𝒰_n`.** -/
theorem measurableSet_graph_removedSet {p : ConstructionParams d} {n : ℕ}
    {H : Ω → Set (Label d)} (hU : HasMeasListing fun ω => removedBalls (H ω) n) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ removedSet p n (H q.1)} :=
  (hasBallListing_removedSet hU).measurableSet_graph

/-- **The graph of `𝒲_i`.** -/
theorem measurableSet_graph_dilatedSet {p : ConstructionParams d} {n : ℕ}
    {H : Ω → Set (Label d)} {i : Fin 8}
    (hW : HasMeasListing fun ω => dilatedBalls p n (H ω) i) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ dilatedSet p n (H q.1) i} :=
  (hasBallListing_dilatedSet hW).measurableSet_graph

/-- The graph of `A_i ∩ V_ext` for a random index `i` (the set of the means `c_{zi}`, Section 11). -/
theorem measurableSet_graph_clearA_inter_Vext {p : ConstructionParams d}
    {H : Ω → Set (Label d)} (hO : HasMeasListing fun ω => oldBalls p (H ω)) {i : Ω → Label d}
    (hi : Measurable i) :
    MeasurableSet {q : Ω × Vec d |
      q.2 ∈ clearA (i q.1).center (i q.1).radius ∩ Vext p (H q.1)} :=
  (measurableSet_graph_clearA (measurable_labelCenter.comp hi)
    (measurable_labelRadius.comp hi)).inter (measurableSet_graph_Vext hO)

/-- The graph of `A_{D'} ∖ K` for random root data (the set of the means `d̄_{D'}` of l.patch,
Section 11). -/
theorem measurableSet_graph_clearA_diff_obstacle {Bs : Ω → Set (Label d)}
    (h : HasMeasListing Bs) {c : Ω → Vec d} {R : Ω → ℝ} (hc : Measurable c)
    (hR : Measurable R) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ clearA (c q.1) (R q.1) \ obstacleSet (Bs q.1)} :=
  (measurableSet_graph_clearA hc hR).diff (measurableSet_graph_obstacleSet h)

/-! ### The active union of l.patch -/

/-- The union of the components of a union of balls lying in `D` is the union of the balls whose
component lies in `D`. -/
theorem activeUnion_eq (U D : Set (Vec d)) :
    (⋃ x ∈ {x ∈ U | connectedComponentIn U x ⊆ D}, connectedComponentIn U x) =
      {y | y ∈ U ∧ connectedComponentIn U y ⊆ D} := by
  ext y
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨x, ⟨_, hxD⟩, hy⟩
    refine ⟨connectedComponentIn_subset U x hy, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hxD
  · rintro ⟨hy, hD⟩
    exact ⟨y, ⟨hy, hD⟩, mem_connectedComponentIn hy⟩

/-- **The active union `V_A`** (the components of a listed union of balls which lie in a listed
random open set) is a listed random open set. -/
theorem hasBallListing_activeUnion {Bs : Ω → Set (Label d)} (h : HasMeasListing Bs)
    {D : Ω → Set (Vec d)} (hD : HasBallListing D) :
    HasBallListing fun ω =>
      ⋃ x ∈ {x ∈ ballsSet (Bs ω) | connectedComponentIn (ballsSet (Bs ω)) x ⊆ D ω},
        connectedComponentIn (ballsSet (Bs ω)) x := by
  have hU := hasBallListing_ballsSet h
  have hsel : HasMeasListing fun ω =>
      {β ∈ Bs ω | connectedComponentIn (ballsSet (Bs ω)) β.center ⊆ D ω} := by
    refine h.filter (P := fun ω β => connectedComponentIn (ballsSet (Bs ω)) β.center ⊆ D ω) ?_
    have hcomp : HasBallListing fun s : Ω × Label d =>
        connectedComponentIn (ballsSet (Bs s.1)) s.2.center :=
      (hU.comp (φ := Prod.fst (β := Label d)) measurable_fst).component
        (measurable_labelCenter.comp measurable_snd)
    exact hcomp.measurableSet_subset (hD.comp (φ := Prod.fst (β := Label d)) measurable_fst)
  have heq : (fun ω => ⋃ x ∈ {x ∈ ballsSet (Bs ω) |
        connectedComponentIn (ballsSet (Bs ω)) x ⊆ D ω},
          connectedComponentIn (ballsSet (Bs ω)) x) =
      fun ω => ballsSet {β ∈ Bs ω |
        connectedComponentIn (ballsSet (Bs ω)) β.center ⊆ D ω} := by
    funext ω
    rw [activeUnion_eq]
    -- a point of the ball of `β` has the same component as the centre of `β`
    have key : ∀ β ∈ Bs ω, ∀ y ∈ eBall β.center β.radius,
        connectedComponentIn (ballsSet (Bs ω)) y =
          connectedComponentIn (ballsSet (Bs ω)) β.center := by
      intro β hβ y hy
      have hr : 0 < β.radius := (vecEuclideanNorm_nonneg _).trans_lt hy
      have hc : β.center ∈ eBall β.center β.radius := by
        change vecEuclideanNorm (β.center - β.center) < β.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact hr
      have hsub : eBall β.center β.radius ⊆ ballsSet (Bs ω) :=
        subset_biUnion_of_mem (u := fun β : Label d => eBall β.center β.radius) hβ
      have hconn : IsPreconnected (eBall β.center β.radius) := by
        have h : eBall β.center β.radius = euclideanBall β.center β.radius := by
          ext z
          exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
        rw [h]
        exact (isOpenBoundedConvexDomain_euclideanBall β.center hr).convex.isPreconnected
      exact (connectedComponentIn_eq (hconn.subset_connectedComponentIn hc hsub hy)).symm
    ext y
    constructor
    · rintro ⟨hy, hyD⟩
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion (show β ∈ {β ∈ Bs ω | _} from ⟨hβ, key β hβ y hyβ ▸ hyD⟩) hyβ
    · intro hy
      obtain ⟨β, ⟨hβ, hβD⟩, hyβ⟩ := mem_iUnion₂.1 hy
      exact ⟨mem_biUnion hβ hyβ, (key β hβ y hyβ).symm ▸ hβD⟩
  rw [heq]
  exact hasBallListing_ballsSet hsel

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
