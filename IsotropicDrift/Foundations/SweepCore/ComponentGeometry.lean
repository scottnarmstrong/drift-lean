/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Geometry
import Mathlib.Topology.Connected.LocallyConnected
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Local finiteness and the components of the sweep

The corrections at Section 8 involve finitely many balls.
The sweep components are open, disjoint and countable, as required
for summing the estimates at Section 8.
-/

public section

open MeasureTheory Set
open scoped Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private theorem isOpen_sweep_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- The ball unions in the sweep are open. -/
theorem isOpen_sweep_ballsSet (Us : Set (Label d)) : IsOpen (ballsSet Us) :=
  isOpen_iUnion fun β => isOpen_iUnion fun _ => isOpen_sweep_eBall β.center β.radius

/-- The sweep set in Section 8 is open. -/
theorem isOpen_sweepSet (Us : Set (Label d)) (VA : Set (Vec d)) :
    IsOpen (sweepSet n Us VA) := by
  apply isOpen_iUnion
  intro β
  apply isOpen_iUnion
  intro _
  apply isOpen_iUnion
  intro _
  unfold sweepBall
  split <;> exact isOpen_sweep_eBall _ _

/-- The active family is a union of open components (Section 8). -/
theorem isOpen_activeUnion {Us Vs : Set (Label d)} {c : Vec d} {R : ℝ}
    {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hA : IsActiveUnion Us Vs c R J VA) : IsOpen VA := by
  obtain ⟨F, hF, _, rfl⟩ := hA
  apply isOpen_sUnion
  intro D hD
  obtain ⟨x, _, rfl⟩ := hF D hD
  exact (isOpen_sweep_ballsSet Vs).connectedComponentIn

/-- Any original ball intersecting the active union is inside it
(Section 8). -/
theorem originalBall_subset_activeUnion_of_inter {Us Vs : Set (Label d)}
    {c : Vec d} {R : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hA : IsActiveUnion Us Vs c R J VA) (hUV : ballsSet Us ⊆ ballsSet Vs)
    {β : Label d} (hβ : β ∈ Us) (hb : 0 < β.radius)
    (hi : (eBall β.center β.radius ∩ VA).Nonempty) :
    eBall β.center β.radius ⊆ VA := by
  obtain ⟨x, hxB, hxA⟩ := hi
  obtain ⟨F, hF, _, rfl⟩ := hA
  obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hxA
  obtain ⟨y, _, rfl⟩ := hF D hD
  have hB : eBall β.center β.radius ⊆ ballsSet Vs :=
    fun _ h => hUV (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, h⟩⟩)
  have hconn : IsPreconnected (eBall β.center β.radius) := by
    rw [GoodLambda.eBall_eq_roundBall β.center hb]
    exact (convex_euclideanBall _ _).isPreconnected
  have hh := hconn.subset_connectedComponentIn hxB hB
  rw [← connectedComponentIn_eq hxD] at hh
  exact hh.trans (subset_sUnion_of_mem hD)

/-- The actual balls of a locally finite hierarchy form a countable family. -/
theorem countable_sweep_hierarchy {Us : Set (Label d)} (hU : IsHierarchy n Us) : Us.Countable := by
  have hcover : Us ⊆ ⋃ k : ℕ, {β ∈ Us | β.center ∈ Metric.ball 0 (k : ℝ)} := by
    intro β hβ
    obtain ⟨k, hk⟩ := exists_nat_gt ‖β.center‖
    exact mem_iUnion.mpr ⟨k, hβ, by simpa only [Metric.mem_ball, dist_zero_right] using hk⟩
  exact (Set.countable_iUnion fun (k : ℕ) =>
    (hU.2 (Metric.ball 0 (k : ℝ)) Metric.isBounded_ball).countable).mono hcover

private theorem bounded_sweep_eBall (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  Metric.isBounded_ball.subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm (y - x)).trans_lt hy)

/-- Only finitely many ball labels enter the sweep, because their
centers belong to the bounded active union (Section 8). -/
theorem finite_sweep_labels {Us : Set (Label d)} (hU : IsHierarchy n Us)
    {VA : Set (Vec d)} (hA : Bornology.IsBounded VA) :
    {β ∈ Us | eBall β.center β.radius ⊆ VA}.Finite := by
  apply (hU.2 VA hA).subset
  intro β hβ
  refine ⟨hβ.1, hβ.2 ?_⟩
  change vecEuclideanNorm (β.center - β.center) < β.radius
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact (hU.1 β hβ.1).1

/-- The active union is bounded in either case of Section 8. -/
theorem bounded_activeUnion {Us Vs : Set (Label d)} {c : Vec d} {R : ℝ}
    {dom : SweepDomain} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hi : SweepInput Us Vs c R dom VA J) : Bornology.IsBounded VA := by
  cases dom with
  | outward => exact (bounded_sweep_eBall c R).subset (subset_closure.trans (hi.2.2 rfl))
  | inward r =>
    exact (bounded_sweep_eBall c r).subset (activeUnion_subset_sweepBprime hi.1 hi.2.1)

/-- An open sweep set is the disjoint countable union of its open
components, as used at Section 8 and Section 13. -/
theorem sweep_components_cover {W : Set (Vec d)} (hW : IsOpen W) :
    let I := ↥(components W)
    let D : I → Set (Vec d) := Subtype.val
    Countable I ∧ (∀ i, IsOpen (D i)) ∧ Pairwise (Disjoint on D) ∧ (⋃ i, D i) = W := by
  intro I D
  have ho (i : I) : IsOpen (D i) := by
    obtain ⟨x, _, hx⟩ := i.property
    rw [← show connectedComponentIn W x = D i from hx]
    exact hW.connectedComponentIn
  have hn (i : I) : (D i).Nonempty := by
    obtain ⟨x, hxW, h⟩ := i.property
    refine ⟨x, ?_⟩
    change x ∈ (i : Set (Vec d))
    rw [← h]
    exact mem_connectedComponentIn hxW
  have hd : Pairwise (Disjoint on D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x, _, hx⟩ := i.property
    obtain ⟨y, _, hy⟩ := j.property
    have hi' : z ∈ connectedComponentIn W x := hx.symm ▸ hi
    have hj' : z ∈ connectedComponentIn W y := hy.symm ▸ hj
    exact hij (Subtype.ext (hx.symm.trans ((connectedComponentIn_eq hi').trans
      ((connectedComponentIn_eq hj').symm.trans hy))))
  refine ⟨hd.countable_of_isOpen_disjoint ho hn, ho, hd, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y, _, hy⟩ := i.property
    exact connectedComponentIn_subset W y (hy.symm ▸ hi)
  · intro hx
    exact mem_iUnion.mpr ⟨⟨connectedComponentIn W x, x, hx, rfl⟩, mem_connectedComponentIn hx⟩

end IsotropicDrift.Foundations.SweepCore
