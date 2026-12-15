/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasGeometry.Averages
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Cutoffs
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Obstacles
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Sets
public import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The random geometry of `d.update` is measurable (Section 11)

The statements for a random state whose labels are admissible hierarchies at stage `n`, measurable
for the configuration σ-algebra, with no further hypothesis, at all large scales.

* `updateGeometry_listings`: the families of balls, the root balls, the index sets `I_z` are listed;
* `updateGeometry_holes`: the holes are listed;
* `updateGeometry_cutoffs`: the cutoffs are jointly measurable;
* `updateGeometry_graphs`: the random sets have measurable graphs.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

universe u

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {d : ℕ}

/-- **The random families of balls and the index sets of the update are listed.** -/
theorem updateGeometry_listings (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ) (st : Ω → State d),
      (∀ ω, IsAdmissibleHierarchy S n (st ω).labels) →
      Measurable[_, configSigma (Label d)] (fun ω => (st ω).labels) →
      HasMeasListing (fun ω => (st ω).labels) ∧
        HasMeasListing (fun ω => oldBalls p (st ω).labels) ∧
        HasMeasListing (fun ω => holeBalls p (st ω).labels) ∧
        HasMeasListing (fun ω => obstacleBalls 2.50 (holeList (st ω).labels)) ∧
        (∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (st ω).labels), 0 < B.radius) ∧
        HasMeasListing (fun ω => oldRoots p (st ω)) ∧
        (∀ i : Fin 8, HasMeasListing (fun ω => dilatedBalls p n (st ω).labels i)) ∧
        HasMeasListing (fun ω => removedBalls (st ω).labels n) ∧
        (∀ (s : Ω → ℝ), Measurable s → ∀ z : Fin d → ℤ,
          HasMeasListing (fun ω => annIndex p (st ω) (s ω) z)) := by
  refine (hasMeasListing_updateBalls hd).mono fun K α S h Ω _ p n st hH hm => ?_
  obtain ⟨hl, hold, hhole, -, hob, hdil, hrem⟩ := h p n (fun ω => (st ω).labels) hH hm
  have hroots := hasMeasListing_oldRoots (p := p) (st := st) hold
  exact ⟨hl, hold, hhole, hob, fun ω => holeObstacle_radius_pos hd (hH ω), hroots, hdil, hrem,
    fun s hs z => hasMeasListing_annIndex hroots hs z⟩

/-- **A measurable listing of the holes** of a random admissible hierarchy. -/
theorem updateGeometry_holes (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ) (H : Ω → Set (Label d)),
      (∀ ω, IsAdmissibleHierarchy S n (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      ∃ (D : ℕ → Ω → Hole d) (J : Ω → Set ℕ),
        (∀ j ω, D j ω = holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H ω))))
          (D j ω).rootCenter (D j ω).rootRadius) ∧
        (∀ j, Measurable fun ω => (D j ω).rootCenter) ∧
        (∀ j, Measurable fun ω => (D j ω).rootRadius) ∧
        (∀ j, Measurable fun ω => holeGen p (H ω) (D j ω)) ∧
        (∀ j, HasBallListing fun ω => (D j ω).carrier) ∧
        (∀ j, MeasurableSet {q : Ω × Vec d | q.2 ∈ (D j q.1).carrier}) ∧
        (∀ j, MeasurableSet {ω | j ∈ J ω}) ∧
        (∀ ω, InjOn (fun j => D j ω) (J ω)) ∧
        (∀ ω, (fun j => D j ω) '' J ω = holes p (H ω)) := by
  refine (hasMeasListing_oldObstacle_holeObstacle hd).mono fun K α S h Ω _ p n H hH hm => ?_
  exact exists_hole_listing (h n H hH hm).2 fun ω => holeObstacle_radius_pos hd (hH ω)

/-- **The cutoffs of the update are jointly measurable**: `η_z`, `φ_i`, `λ_i`, `Π` for random
indices `i`, and the cutoffs `ζ_D` of l.patch for random root data. -/
theorem updateGeometry_cutoffs (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ) (st : Ω → State d),
      (∀ ω, IsAdmissibleHierarchy S n (st ω).labels) →
      Measurable[_, configSigma (Label d)] (fun ω => (st ω).labels) →
      (∀ (s : ℝ) (z : Fin d → ℤ), Measurable fun q : Ω × Vec d => etaPart (st q.1) s z q.2) ∧
        (∀ i : Ω → Label d, Measurable i →
          Measurable (fun q : Ω × Vec d => annularRamp p (st q.1) (i q.1) q.2) ∧
          Measurable (fun q : Ω × Vec d => lamAnn p (st q.1) (i q.1) q.2)) ∧
        Measurable (fun q : Ω × Vec d => piAnn p (st q.1) q.2) ∧
        (∀ (c : Ω → Vec d) (r : Ω → ℝ), Measurable c → Measurable r →
          Measurable fun q : Ω × Vec d => holeCutoff p (st q.1).labels
            (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (st q.1).labels)))
              (c q.1) (r q.1)) q.2) := by
  refine (updateGeometry_listings hd).mono fun K α S h Ω _ p n st hH hm => ?_
  obtain ⟨hl, -, -, hob, hpos, hroots, -⟩ := h p n st hH hm
  refine ⟨fun s z => measurable_etaPart_joint hl s z, fun i hi => ⟨?_, ?_⟩, ?_,
    fun c r hc hr => ?_⟩
  · exact measurable_annularRamp (X := Ω × Vec d) hroots measurable_fst (hi.comp measurable_fst)
      measurable_snd
  · exact measurable_lamAnn (X := Ω × Vec d) hroots measurable_fst (hi.comp measurable_fst)
      measurable_snd
  · exact measurable_piAnn (X := Ω × Vec d) hroots measurable_fst measurable_snd
  · exact measurable_holeCutoff (X := Ω × Vec d) (H := fun ω => (st ω).labels) hob hpos
      measurable_fst (hc.comp measurable_fst) (hr.comp measurable_fst) measurable_snd

/-- **The random sets of the update have measurable graphs.** -/
theorem updateGeometry_graphs (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ {Ω : Type u} [MeasurableSpace Ω]
      (p : ConstructionParams d) (n : ℕ) (st : Ω → State d),
      (∀ ω, IsAdmissibleHierarchy S n (st ω).labels) →
      Measurable[_, configSigma (Label d)] (fun ω => (st ω).labels) →
      MeasurableSet {q : Ω × Vec d | q.2 ∈ holeUnion p (st q.1)} ∧
        MeasurableSet {q : Ω × Vec d | q.2 ∈ obstacleSet (holeBalls p (st q.1).labels)} ∧
        MeasurableSet {q : Ω × Vec d | q.2 ∈ obstacleSet (oldBalls p (st q.1).labels)} ∧
        MeasurableSet {q : Ω × Vec d | q.2 ∈ Vext p (st q.1).labels} ∧
        MeasurableSet {q : Ω × Vec d | q.2 ∈ removedSet p n (st q.1).labels} ∧
        (∀ i : Fin 8,
          MeasurableSet {q : Ω × Vec d | q.2 ∈ dilatedSet p n (st q.1).labels i}) := by
  refine (updateGeometry_listings hd).mono fun K α S h Ω _ p n st hH hm => ?_
  obtain ⟨-, hold, hhole, hob, hpos, -, hdil, hrem, -⟩ := h p n st hH hm
  exact ⟨measurableSet_graph_holeUnion hob hpos,
    measurableSet_graph_obstacleSet (Bs := fun ω => holeBalls p (st ω).labels) hhole,
    measurableSet_graph_obstacleSet (Bs := fun ω => oldBalls p (st ω).labels) hold,
    measurableSet_graph_Vext (H := fun ω => (st ω).labels) hold,
    measurableSet_graph_removedSet (H := fun ω => (st ω).labels) hrem,
    fun i => measurableSet_graph_dilatedSet (H := fun ω => (st ω).labels) (hdil i)⟩

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
