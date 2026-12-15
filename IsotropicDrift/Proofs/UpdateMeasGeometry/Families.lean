/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.UpdateMeasGeometry.OpenSets
import IsotropicDrift.Proofs.Fill.ConfigurationEnumeration
import IsotropicDrift.Foundations.SweepCore.BorelLabels
import IsotropicDrift.Proofs.Enlargement.FiniteConfigurations
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor

/-!
# Listings of random labels and random labelled balls (Section 11)

A random configuration of labels with locally finite centres, and a random configuration of
labelled balls carrying distinct labels of such a family, are listed by countably many measurable
maps as soon as they are measurable for the configuration σ-algebra.  The unions of the balls of
listed families are listed random open sets.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-! ### Coordinates of labels and labelled balls -/

theorem measurable_label_toTuple : Measurable (Label.toTuple : Label d → Vec d × ℝ × ℕ) :=
  Measurable.of_comap_le le_rfl

@[fun_prop]
theorem measurable_labelCenter : Measurable fun β : Label d => β.center :=
  measurable_label_toTuple.fst

@[fun_prop]
theorem measurable_labelRadius : Measurable fun β : Label d => β.radius :=
  measurable_label_toTuple.snd.fst

@[fun_prop]
theorem measurable_labelGeneration : Measurable fun β : Label d => β.generation :=
  measurable_label_toTuple.snd.snd

/-- A label-valued map is measurable if its three coordinates are. -/
theorem measurable_labelMk {X : Type*} [MeasurableSpace X] {c : X → Vec d} {r : X → ℝ}
    {k : X → ℕ} (hc : Measurable c) (hr : Measurable r) (hk : Measurable k) :
    Measurable fun x => (⟨c x, r x, k x⟩ : Label d) :=
  measurable_comap_iff.2 (hc.prodMk (hr.prodMk hk))

private theorem measurable_lball_tuple :
    Measurable fun B : LBall d => (B.label, B.center, B.radius) :=
  Measurable.of_comap_le le_rfl

@[fun_prop]
theorem measurable_lballLabel : Measurable fun B : LBall d => B.label :=
  measurable_lball_tuple.fst

@[fun_prop]
theorem measurable_lballCenter : Measurable fun B : LBall d => B.center :=
  measurable_lball_tuple.snd.fst

@[fun_prop]
theorem measurable_lballRadius : Measurable fun B : LBall d => B.radius :=
  measurable_lball_tuple.snd.snd

/-- A labelled-ball-valued map is measurable if its three coordinates are. -/
theorem measurable_lballMk {X : Type*} [MeasurableSpace X] {β : X → Label d} {c : X → Vec d}
    {r : X → ℝ} (hβ : Measurable β) (hc : Measurable c) (hr : Measurable r) :
    Measurable fun x => (⟨β x, c x, r x⟩ : LBall d) :=
  measurable_comap_iff.2 (hβ.prodMk (hc.prodMk hr))

theorem measurable_lballToLabel : Measurable (LBall.toLabel : LBall d → Label d) :=
  measurable_labelMk measurable_lballCenter measurable_lballRadius
    (measurable_labelGeneration.comp measurable_lballLabel)

instance instMeasurableEqLabelGeometry : MeasurableEq (Label d) := by
  obtain ⟨e, he⟩ := exists_fillLabel_real_embedding d
  refine ⟨?_⟩
  have h : diagonal (Label d) = {p | e p.1 = e p.2} := by
    ext p
    exact ⟨fun h => congrArg e h, fun h => he.injective h⟩
  rw [h]
  exact measurableSet_eq_fun (he.measurable.comp measurable_fst)
    (he.measurable.comp measurable_snd)

private theorem exists_lball_real_embedding (d : ℕ) :
    ∃ e : LBall d → ℝ, MeasurableEmbedding e := by
  obtain ⟨f, hf⟩ := exists_fillLabel_real_embedding d
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_real (α := Vec d × ℝ)
  obtain ⟨k, hk⟩ := exists_measurableEmbedding_real (α := ℝ × ℝ)
  have h : MeasurableEmbedding fun B : LBall d => (B.label, B.center, B.radius) := by
    let u : LBall d ≃ᵐ Label d × Vec d × ℝ := {
      toEquiv := ⟨fun B => (B.label, B.center, B.radius), fun t => ⟨t.1, t.2.1, t.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
      measurable_toFun := measurable_lball_tuple
      measurable_invFun := measurable_lballMk measurable_fst measurable_snd.fst
        measurable_snd.snd }
    exact u.measurableEmbedding
  exact ⟨fun B => k (f B.label, g (B.center, B.radius)),
    hk.comp ((hf.prodMap hg).comp h)⟩

instance instMeasurableEqLBallGeometry : MeasurableEq (LBall d) := by
  obtain ⟨e, he⟩ := exists_lball_real_embedding d
  refine ⟨?_⟩
  have h : diagonal (LBall d) = {p | e p.1 = e p.2} := by
    ext p
    exact ⟨fun h => congrArg e h, fun h => he.injective h⟩
  rw [h]
  exact measurableSet_eq_fun (he.measurable.comp measurable_fst)
    (he.measurable.comp measurable_snd)

instance instNonemptyLabelGeometry : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩

instance instNonemptyLBallGeometry : Nonempty (LBall d) := ⟨⟨⟨0, 0, 0⟩, 0, 0⟩⟩

/-! ### Listings from the configuration σ-algebra -/

private theorem measurable_centerFloor : Measurable fun β : Label d => ⌊‖β.center‖⌋₊ :=
  (measurable_norm.comp measurable_labelCenter).nat_floor

private theorem mem_closedBall_of_floor {x : Vec d} {k : ℕ} (h : ⌊‖x‖⌋₊ = k) :
    x ∈ Metric.closedBall (0 : Vec d) ((k : ℝ) + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 := Nat.lt_floor_add_one ‖x‖
  rw [h] at h2
  exact h2.le

/-- **A random hierarchy is listed**: a `configSigma`-measurable random family of labels with
locally finite centres. -/
theorem hasMeasListing_labels {H : Ω → Set (Label d)}
    (hH : Measurable[_, configSigma (Label d)] H)
    (hfin : ∀ ω, ∀ E : Set (Vec d), Bornology.IsBounded E → {β ∈ H ω | β.center ∈ E}.Finite) :
    HasMeasListing H := by
  obtain ⟨e, he⟩ := exists_fillLabel_real_embedding d
  refine hasMeasListing_of_configSigma e he hH _ measurable_centerFloor fun ω k => ?_
  exact (hfin ω _ (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := (k : ℝ) + 1))).subset
    fun β hβ => ⟨hβ.1, mem_closedBall_of_floor hβ.2⟩

/-- A random family of labelled balls with distinct labels taken from a locally finite random
family of labels is listed. -/
theorem hasMeasListing_lballs {H : Ω → Set (Label d)} {F : Ω → Set (LBall d)}
    (hF : Measurable[_, configSigma (LBall d)] F)
    (hfin : ∀ ω, ∀ E : Set (Vec d), Bornology.IsBounded E → {β ∈ H ω | β.center ∈ E}.Finite)
    (hmem : ∀ ω, ∀ B ∈ F ω, B.label ∈ H ω) (hinj : ∀ ω, InjOn LBall.label (F ω)) :
    HasMeasListing F := by
  obtain ⟨e, he⟩ := exists_lball_real_embedding d
  refine hasMeasListing_of_configSigma e he hF _
    (measurable_centerFloor.comp measurable_lballLabel) fun ω k => ?_
  refine Set.Finite.of_injOn (f := LBall.label)
    (t := {β ∈ H ω | β.center ∈ Metric.closedBall (0 : Vec d) ((k : ℝ) + 1)})
    (fun B hB => ⟨hmem ω B hB.1, mem_closedBall_of_floor hB.2⟩)
    ((hinj ω).mono fun _ h => h.1) (hfin ω _ Metric.isBounded_closedBall)

/-! ### Unions of listed families -/

/-- The union of the open balls of a listed random family of labelled balls. -/
theorem hasBallListing_ballsUnion {Bs : Ω → Set (LBall d)} (h : HasMeasListing Bs) :
    HasBallListing (fun ω => ballsUnion (Bs ω)) :=
  HasBallListing.biUnion_ball h (c := fun q => q.2.center) (r := fun q => q.2.radius)
    (measurable_lballCenter.comp measurable_snd) (measurable_lballRadius.comp measurable_snd)

/-- The union of the open balls of a listed random family of labels. -/
theorem hasBallListing_ballsSet {Bs : Ω → Set (Label d)} (h : HasMeasListing Bs) :
    HasBallListing (fun ω => ballsSet (Bs ω)) :=
  HasBallListing.biUnion_ball h (c := fun q => q.2.center) (r := fun q => q.2.radius)
    (measurable_labelCenter.comp measurable_snd) (measurable_labelRadius.comp measurable_snd)

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
