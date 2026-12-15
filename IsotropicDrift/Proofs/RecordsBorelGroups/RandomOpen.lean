/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.RandomSets
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Ambient.EuclideanNorm
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Random open sets (Section 13, "hence Borel")

A random open set is a family of open sets of `ℝ^d` such that membership of every fixed point is
an event.  Its intersections with other random open sets are then tested on a countable dense set
of points, so that the geometric clauses of the repair (balls meeting regions, raw clusters
meeting cubes, diameters) are events.
-/

public section

open MeasureTheory Set TopologicalSpace
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A countable dense family of points of `ℝ^d`. -/
@[expose] noncomputable def rbgPt (d : ℕ) : ℕ → PDE.Vec d := denseSeq (PDE.Vec d)

theorem rbg_exists_pt {U : Set (PDE.Vec d)} (hU : IsOpen U) (h : U.Nonempty) :
    ∃ m, rbgPt d m ∈ U :=
  (denseRange_denseSeq (PDE.Vec d)).exists_mem_open hU h

/-- A random open set. -/
@[expose] def RbgOpen (U : Ω → Set (PDE.Vec d)) : Prop :=
  (∀ ω, IsOpen (U ω)) ∧ ∀ x, Measurable fun ω => x ∈ U ω

theorem rbg_isOpen_eBall (c : PDE.Vec d) (r : ℝ) : IsOpen (eBall c r) :=
  isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem rbg_measurable_norm_sub {f g : Ω → PDE.Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => PDE.vecEuclideanNorm (f ω - g ω) :=
  PDE.continuous_vecEuclideanNorm.measurable.comp (hf.sub hg)

theorem rbgOpen_eBall {c : Ω → PDE.Vec d} {r : Ω → ℝ} (hc : Measurable c) (hr : Measurable r) :
    RbgOpen fun ω => eBall (c ω) (r ω) :=
  ⟨fun _ => rbg_isOpen_eBall _ _, fun _ =>
    (rbg_measurable_norm_sub measurable_const hc).lt hr⟩

theorem RbgOpen.union {U V : Ω → Set (PDE.Vec d)} (hU : RbgOpen U) (hV : RbgOpen V) :
    RbgOpen fun ω => U ω ∪ V ω :=
  ⟨fun ω => (hU.1 ω).union (hV.1 ω), fun x => (hU.2 x).or (hV.2 x)⟩

theorem RbgOpen.inter {U V : Ω → Set (PDE.Vec d)} (hU : RbgOpen U) (hV : RbgOpen V) :
    RbgOpen fun ω => U ω ∩ V ω :=
  ⟨fun ω => (hU.1 ω).inter (hV.1 ω), fun x => (hU.2 x).and (hV.2 x)⟩

/-- A countable union over a random set of indices. -/
theorem rbgOpen_biUnion {ι : Type*} [Countable ι] {A : Ω → Set ι}
    {U : ι → Ω → Set (PDE.Vec d)} (hA : ∀ i, Measurable fun ω => i ∈ A ω)
    (hU : ∀ i, RbgOpen (U i)) : RbgOpen fun ω => ⋃ i ∈ A ω, U i ω := by
  refine ⟨fun ω => isOpen_biUnion fun i _ => (hU i).1 ω, fun x => ?_⟩
  have he : (fun ω => x ∈ ⋃ i ∈ A ω, U i ω) = fun ω => ∃ i, i ∈ A ω ∧ x ∈ U i ω := by
    funext ω
    simp only [mem_iUnion, exists_prop]
  rw [he]
  exact Measurable.exists fun i => (hA i).and ((hU i).2 x)

/-- Two random open sets meet on an event. -/
theorem rbg_measurable_inter_nonempty {U V : Ω → Set (PDE.Vec d)} (hU : RbgOpen U)
    (hV : RbgOpen V) : Measurable fun ω => (U ω ∩ V ω).Nonempty := by
  have he : (fun ω => (U ω ∩ V ω).Nonempty) =
      fun ω => ∃ m, rbgPt d m ∈ U ω ∧ rbgPt d m ∈ V ω := by
    funext ω
    exact propext ⟨fun h => rbg_exists_pt ((hU.1 ω).inter (hV.1 ω)) h, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  rw [he]
  exact Measurable.exists fun m => (hU.2 _).and (hV.2 _)

theorem rbg_measurable_nonempty {U : Ω → Set (PDE.Vec d)} (hU : RbgOpen U) :
    Measurable fun ω => (U ω).Nonempty := by
  have h := rbg_measurable_inter_nonempty hU hU
  simpa only [inter_self] using h

/-- A uniform bound on the Euclidean distances of the points of a random open set is an
event. -/
theorem rbg_measurable_forall_dist_le {U : Ω → Set (PDE.Vec d)} (hU : RbgOpen U)
    {M : Ω → ℝ} (hM : Measurable M) :
    Measurable fun ω => ∀ y ∈ U ω, ∀ y' ∈ U ω, PDE.vecEuclideanNorm (y - y') ≤ M ω := by
  have he : (fun ω => ∀ y ∈ U ω, ∀ y' ∈ U ω, PDE.vecEuclideanNorm (y - y') ≤ M ω) =
      fun ω => ∀ m m', rbgPt d m ∈ U ω → rbgPt d m' ∈ U ω →
        PDE.vecEuclideanNorm (rbgPt d m - rbgPt d m') ≤ M ω := by
    funext ω
    refine propext ⟨fun h m m' hm hm' => h _ hm _ hm', fun h y hy y' hy' => ?_⟩
    by_contra! hlt
    let O : Set (PDE.Vec d × PDE.Vec d) :=
      (U ω ×ˢ U ω) ∩ {q | M ω < PDE.vecEuclideanNorm (q.1 - q.2)}
    have hO : IsOpen O := ((hU.1 ω).prod (hU.1 ω)).inter
      (isOpen_lt continuous_const (PDE.continuous_vecEuclideanNorm.comp
        (continuous_fst.sub continuous_snd)))
    have hdense : DenseRange (Prod.map (rbgPt d) (rbgPt d)) :=
      (denseRange_denseSeq (PDE.Vec d)).prodMap (denseRange_denseSeq (PDE.Vec d))
    obtain ⟨⟨m, m'⟩, hmm⟩ := hdense.exists_mem_open hO ⟨(y, y'), ⟨hy, hy'⟩, hlt⟩
    exact absurd (h m m' hmm.1.1 hmm.1.2) (not_le.2 hmm.2)
  rw [he]
  exact Measurable.forall fun m => Measurable.forall fun m' =>
    (hU.2 _).imp ((hU.2 _).imp (measurable_const.le' hM))

/-- The open cube is open. -/
theorem rbg_isOpen_cube (x : PDE.Vec d) (R : ℝ) : IsOpen (cube x R) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem rbgOpen_cube {c : Ω → PDE.Vec d} (hc : Measurable c) (R : ℝ) :
    RbgOpen fun ω => cube (c ω) R := by
  refine ⟨fun ω => rbg_isOpen_cube _ _, fun x => ?_⟩
  have he : (fun ω => x ∈ cube (c ω) R) =
      fun ω => ∀ i, c ω i - R / 2 < x i ∧ x i < c ω i + R / 2 := by
    funext ω
    simp only [cube, mem_univ_pi, mem_Ioo]
  rw [he]
  refine Measurable.forall fun i => ?_
  have hi : Measurable fun ω => c ω i := (measurable_pi_apply i).comp hc
  exact ((hi.sub_const _).lt measurable_const).and (measurable_const.lt (hi.add_const _))

end IsotropicDrift.Proofs.RecordsBorelGroups

end
