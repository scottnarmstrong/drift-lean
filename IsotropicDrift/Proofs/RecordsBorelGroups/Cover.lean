/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.RandomOpen
public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.Configurations
import IsotropicDrift.Proofs.ContrLocality.Selection
import IsotropicDrift.Proofs.Fill.SamplingComponents
import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Connected.Basic

/-!
# Components, holes and regions of a listed random family of balls (Section 13, Section 7)

For a random family of balls listed by countably many measurable maps, the connected component of
the union containing the ball `i` is the union of the balls reachable from `i` along overlapping
balls, so it is a random open set; the root balls, the rooted components (the holes) and the
region `I(B)` of a random open set `B` are Borel.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A listed random family of labelled balls of positive radius. -/
structure RbgCover (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) where
  /-- The balls. -/
  ℓ : ℕ → Ω → LBall d
  /-- The indices present. -/
  S : Ω → Set ℕ
  hℓ : ∀ i, Measurable (ℓ i)
  hS : ∀ i, Measurable fun ω => i ∈ S ω
  pos : ∀ ω, ∀ i ∈ S ω, 0 < (ℓ i ω).radius

namespace RbgCover

variable (C : RbgCover Ω d)

/-- The family of balls. -/
@[expose] def balls (ω : Ω) : Set (LBall d) := (fun i => C.ℓ i ω) '' C.S ω

theorem measurable_center (i : ℕ) : Measurable fun ω => (C.ℓ i ω).center :=
  continuous_ball_center.measurable.comp (C.hℓ i)

theorem measurable_radius (i : ℕ) : Measurable fun ω => (C.ℓ i ω).radius :=
  continuous_ball_radius.measurable.comp (C.hℓ i)

theorem measurable_generation (i : ℕ) :
    Measurable fun ω => (C.ℓ i ω).label.generation :=
  (continuous_label_generation.comp continuous_ball_label).measurable.comp (C.hℓ i)

theorem rbgOpen_ball (i : ℕ) : RbgOpen fun ω => (C.ℓ i ω).ball :=
  rbgOpen_eBall (C.measurable_center i) (C.measurable_radius i)

theorem mem_ballsUnion {ω : Ω} {x : PDE.Vec d} :
    x ∈ ballsUnion (C.balls ω) ↔ ∃ i, i ∈ C.S ω ∧ x ∈ (C.ℓ i ω).ball := by
  rw [mem_ballsUnion_iff]
  exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ => ⟨i, hi, h⟩,
    fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, h⟩⟩

theorem rbgOpen_union : RbgOpen fun ω => ballsUnion (C.balls ω) := by
  have he : (fun ω => ballsUnion (C.balls ω)) =
      fun ω => ⋃ i ∈ C.S ω, (C.ℓ i ω).ball := by
    funext ω
    ext x
    simp only [C.mem_ballsUnion, mem_iUnion, exists_prop]
  rw [he]
  exact rbgOpen_biUnion C.hS C.rbgOpen_ball

/-- The ball `j` is reached from the ball `i` along overlapping balls of the family. -/
@[expose] def reach (i j : ℕ) (ω : Ω) : Prop :=
  Relation.ReflTransGen
    (fun a b => b ∈ C.S ω ∧ ((C.ℓ a ω).ball ∩ (C.ℓ b ω).ball).Nonempty) i j

theorem measurable_reach (i j : ℕ) : Measurable (C.reach i j) := by
  refine measurableSet_setOfPred.1 (measurableSet_fill_reachable
    (fun ω a b => b ∈ C.S ω ∧ ((C.ℓ a ω).ball ∩ (C.ℓ b ω).ball).Nonempty)
    (fun a b => measurableSet_setOfPred.2 ((C.hS b).and ?_)) i j)
  exact rbg_measurable_inter_nonempty (C.rbgOpen_ball a) (C.rbgOpen_ball b)

/-- The union of the balls reached from `i`. -/
@[expose] def comp (i : ℕ) (ω : Ω) : Set (PDE.Vec d) :=
  ⋃ j ∈ {j | C.reach i j ω}, (C.ℓ j ω).ball

theorem rbgOpen_comp (i : ℕ) : RbgOpen (C.comp i) :=
  rbgOpen_biUnion (A := fun ω => {j | C.reach i j ω}) (C.measurable_reach i) C.rbgOpen_ball

theorem center_mem_ball {ω : Ω} {i : ℕ} (hi : i ∈ C.S ω) :
    (C.ℓ i ω).center ∈ (C.ℓ i ω).ball :=
  eBall_center_mem (C.pos ω i hi)

/-- The component of the union containing the ball `i` is the union of the balls reached. -/
theorem component_center {ω : Ω} {i : ℕ} (hi : i ∈ C.S ω) :
    connectedComponentIn (ballsUnion (C.balls ω)) (C.ℓ i ω).center = C.comp i ω := by
  set U := ballsUnion (C.balls ω) with hU
  have hsub : ∀ j ∈ C.S ω, (C.ℓ j ω).ball ⊆ U := fun j hj x hx =>
    C.mem_ballsUnion.2 ⟨j, hj, hx⟩
  have hmem : ∀ j, C.reach i j ω → j ∈ C.S ω := by
    intro j h
    induction h with
    | refl => exact hi
    | tail _ h _ => exact h.1
  refine Subset.antisymm (fun v hv => ?_) ?_
  · rw [mem_component_ballsUnion_iff_chain] at hv
    obtain ⟨k, t, ht, hu, hvt, hchain⟩ := hv
    choose idx hidx hidxe using ht
    have hstep : ∀ m : Fin (k + 1), C.reach i (idx m) ω := by
      intro m
      induction m using Fin.induction with
      | zero =>
        refine Relation.ReflTransGen.single ⟨hidx 0, (C.ℓ i ω).center,
          C.center_mem_ball hi, ?_⟩
        rw [← hidxe 0] at hu
        exact hu
      | succ m ih =>
        refine Relation.ReflTransGen.tail ih ⟨hidx _, ?_⟩
        have h := hchain m
        rwa [← hidxe, ← hidxe] at h
    refine mem_biUnion (hstep (Fin.last k)) ?_
    rw [← hidxe] at hvt
    exact hvt
  · refine iUnion₂_subset fun j hj => ?_
    have key : (C.ℓ j ω).ball ⊆ connectedComponentIn U (C.ℓ i ω).center := by
      change C.reach i j ω at hj
      induction hj with
      | refl =>
        exact (eBall_preconnected _ _).subset_connectedComponentIn
          (C.center_mem_ball hi) (hsub i hi)
      | @tail a b _ h ih =>
        obtain ⟨hb, w, hwa, hwb⟩ := h
        have hw := ih hwa
        rw [connectedComponentIn_eq hw]
        exact (eBall_preconnected _ _).subset_connectedComponentIn hwb (hsub b hb)
    exact key

/-- The component of the union through any point of the ball `i`. -/
theorem component_of_mem {ω : Ω} {i : ℕ} (hi : i ∈ C.S ω) {x : PDE.Vec d}
    (hx : x ∈ (C.ℓ i ω).ball) :
    connectedComponentIn (ballsUnion (C.balls ω)) x = C.comp i ω := by
  rw [← C.component_center hi]
  refine (connectedComponentIn_eq ?_).symm
  exact (eBall_preconnected _ _).subset_connectedComponentIn (C.center_mem_ball hi)
    (fun y hy => C.mem_ballsUnion.2 ⟨i, hi, hy⟩) hx

/-- The ball `i` is present and is a root of the family. -/
@[expose] def root (i : ℕ) (ω : Ω) : Prop :=
  i ∈ C.S ω ∧ ∀ j, j ∈ C.S ω → (C.ℓ i ω).label.generation < (C.ℓ j ω).label.generation →
    ¬ (eBall (C.ℓ i ω).center (2.4 * (C.ℓ i ω).radius) ∩ (C.ℓ j ω).ball).Nonempty

theorem measurable_root (i : ℕ) : Measurable (C.root i) := by
  refine (C.hS i).and (Measurable.forall fun j => (C.hS j).imp ?_)
  refine Measurable.imp ?_ (rbg_measurable_inter_nonempty
    (rbgOpen_eBall (C.measurable_center i) ((C.measurable_radius i).const_mul 2.4))
    (C.rbgOpen_ball j)).not
  exact measurableSet_setOfPred.1
    (measurableSet_lt (C.measurable_generation i) (C.measurable_generation j))

theorem isRootBall_iff {ω : Ω} {i : ℕ} :
    IsRootBall (C.balls ω) (C.ℓ i ω) ↔ ∀ j, j ∈ C.S ω →
      (C.ℓ i ω).label.generation < (C.ℓ j ω).label.generation →
      ¬ (eBall (C.ℓ i ω).center (2.4 * (C.ℓ i ω).radius) ∩ (C.ℓ j ω).ball).Nonempty := by
  unfold IsRootBall
  rw [eq_empty_iff_forall_notMem]
  constructor
  · rintro h j hj hlt ⟨x, hx, hxj⟩
    exact h x ⟨hx, mem_ballsUnion_iff.2 ⟨C.ℓ j ω, ⟨⟨j, hj, rfl⟩, hlt⟩, hxj⟩⟩
  · rintro h x ⟨hx, hhigh⟩
    obtain ⟨B, ⟨⟨j, hj, rfl⟩, hlt⟩, hxB⟩ := mem_ballsUnion_iff.1 hhigh
    exact h j hj hlt ⟨x, hx, hxB⟩

/-- The rooted component with root ball `i`. -/
@[expose] def hole (i : ℕ) (ω : Ω) : Hole d :=
  ⟨C.comp i ω, (C.ℓ i ω).center, (C.ℓ i ω).radius⟩

/-- The rooted components of the family are the holes of the root indices. -/
theorem rootedComponents_eq (ω : Ω) :
    rootedComponents (C.balls ω) = (fun i => C.hole i ω) '' {i | C.root i ω} := by
  ext D
  constructor
  · rintro ⟨hD, R, ⟨⟨i, hi, hiR⟩, hroot, hsub⟩, hc, hr⟩
    subst hiR
    have hiS : i ∈ C.S ω := hi
    refine ⟨i, ⟨hiS, C.isRootBall_iff.1 hroot⟩, ?_⟩
    have hcar : D.carrier = C.comp i ω := by
      rw [← C.component_center hiS]
      exact (component_eq_at hD (hsub (C.center_mem_ball hiS))).symm
    cases D
    simp only at hcar hc hr
    simp only [hole, hcar, hc, hr]
  · rintro ⟨i, hi, rfl⟩
    have hiS : i ∈ C.S ω := hi.1
    have hcU : (C.ℓ i ω).center ∈ ballsUnion (C.balls ω) :=
      C.mem_ballsUnion.2 ⟨i, hiS, C.center_mem_ball hiS⟩
    refine ⟨?_, C.ℓ i ω, ⟨⟨i, hiS, rfl⟩, C.isRootBall_iff.2 hi.2, ?_⟩, rfl, rfl⟩
    · exact ⟨_, hcU, C.component_center hiS⟩
    · exact subset_biUnion_of_mem (u := fun j => (C.ℓ j ω).ball)
        (s := {j | C.reach i j ω}) Relation.ReflTransGen.refl

/-- The region `I(B) = B ∪ ⋃ {D : B_{1.85 r_D}(x_D) ∩ B ≠ ∅}` of a random open set is a random
open set. -/
theorem rbgOpen_region {D : Ω → Set (Hole d)}
    (hD : ∀ ω, D ω = rootedComponents (C.balls ω)) {B : Ω → Set (PDE.Vec d)}
    (hB : RbgOpen B) : RbgOpen fun ω => region (D ω) (B ω) := by
  have he : (fun ω => region (D ω) (B ω)) = fun ω => B ω ∪
      ⋃ i ∈ {i | C.root i ω ∧
        (eBall (C.ℓ i ω).center (1.85 * (C.ℓ i ω).radius) ∩ B ω).Nonempty}, C.comp i ω := by
    funext ω
    ext x
    rw [hD ω, C.rootedComponents_eq ω]
    simp only [region, mem_union, mem_iUnion, exists_prop, mem_image, mem_ofPred_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hm, hx⟩
      exact ⟨i, ⟨hi, hm⟩, hx⟩
    · rintro ⟨i, ⟨hi, hm⟩, hx⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hm, hx⟩
  rw [he]
  refine hB.union (rbgOpen_biUnion (fun i => ?_) C.rbgOpen_comp)
  exact (C.measurable_root i).and (rbg_measurable_inter_nonempty
    (rbgOpen_eBall (C.measurable_center i) ((C.measurable_radius i).const_mul 1.85)) hB)

end RbgCover

/-- The pending material is the region of the union of the pending base balls. -/
theorem rbg_pendingMaterial_eq (D : Set (Hole d)) (Q : Set (PendingEntry d)) :
    pendingMaterial D Q =
      region D (⋃ e ∈ Q, eBall e.baseCenter e.baseRadius) := by
  ext x
  simp only [pendingMaterial, region, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨e, he, hx | ⟨h, hh, ⟨y, hy1, hy2⟩, hx⟩⟩
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨h, hh, ⟨y, hy1, mem_biUnion he hy2⟩, hx⟩
  · rintro (⟨e, he, hx⟩ | ⟨h, hh, ⟨y, hy1, hy2⟩, hx⟩)
    · exact ⟨e, he, Or.inl hx⟩
    · obtain ⟨e, he, hy2⟩ := mem_iUnion₂.1 hy2
      exact ⟨e, he, Or.inr ⟨h, hh, ⟨y, hy1, hy2⟩, hx⟩⟩

end IsotropicDrift.Proofs.RecordsBorelGroups

end
