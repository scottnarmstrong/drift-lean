/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentGeometry
import IsotropicDrift.Foundations.Gluing.LevelInterface
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Larger-generation unions and their negligible boundaries

The exposed sets at Section 8 exclude the closures of the larger
balls. On the active components those boundaries are negligible
because the only balls meeting the active union belong to the finite
sweep family (Section 8).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

/-- The larger-generation union from the attached list is the union of
the actual balls with a strict generation cutoff, as in Section 8. -/
theorem higherUnion_nominalList (Us : Set (Label d)) (j : ℕ) :
    higherUnion (nominalList Us) j = ballsSet {β ∈ Us | j < β.generation} := by
  ext x
  unfold higherUnion ballsUnion ballsSet
  simp only [mem_iUnion]
  constructor
  · rintro ⟨B, ⟨⟨⟨β, hβ, rfl⟩, hgen⟩, hx⟩⟩
    exact ⟨β, ⟨hβ, hgen⟩, hx⟩
  · rintro ⟨β, ⟨hβ, hgen⟩, hx⟩
    exact ⟨⟨β, β.center, β.radius⟩, ⟨⟨⟨β, hβ, rfl⟩, hgen⟩, hx⟩⟩

private theorem closure_eBall_ae {c : Vec d} {R : ℝ} (hR : 0 < R) :
    closure (eBall c R) =ᵐ[volume] eBall c R := by
  rw [GoodLambda.eBall_eq_roundBall c hR]
  have h : ∀ᵐ x ∂volume, x ∉ euclideanSphere c R := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using Gluing.volume_euclideanSphere c hR
  have hsub : closure (euclideanBall c R) ⊆ euclideanClosedBall c R :=
    closure_minimal (euclideanBall_subset_euclideanClosedBall c R)
      (isCompact_euclideanClosedBall c hR.le).isClosed
  filter_upwards [h] with x hx
  apply propext
  constructor
  · intro hxc
    by_contra hxU
    exact hx (show euclideanSqDist x c = R ^ 2 from le_antisymm (hsub hxc) (le_of_not_gt hxU))
  · intro hy
    exact subset_closure hy

/-- On the active union, excluding the higher-generation balls and
excluding their closure give the same norm domain up to null sets
(Section 8). -/
theorem higherUnion_ae_eq_closure_on_active {Us Vs : Set (Label d)} {n : ℕ}
    {c : Vec d} {R : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hU : IsHierarchy n Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hA : IsActiveUnion Us Vs c R J VA) (hBound : Bornology.IsBounded VA) (j : ℕ) :
    closure (higherUnion (nominalList Us) j) =ᵐ[volume.restrict VA]
      higherUnion (nominalList Us) j := by
  rw [higherUnion_nominalList]
  let S : Set (Label d) := {β ∈ Us | j < β.generation ∧ eBall β.center β.radius ⊆ VA}
  have hS : S.Finite := (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2⟩)
  let U := ballsSet {β ∈ Us | j < β.generation}
  let U₀ := ballsSet S
  have hN : U ∩ VA ⊆ U₀ := by
    intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx.1
    obtain ⟨hm, hxβ⟩ := mem_iUnion.mp hβ
    have hβA := originalBall_subset_activeUnion_of_inter hA hUV hm.1 (hU.1 β hm.1).1
      ⟨x, hxβ, hx.2⟩
    exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨hm.1, hm.2, hβA⟩, hxβ⟩⟩
  have hsub : U₀ ⊆ U := by
    intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx
    obtain ⟨hm, hxβ⟩ := mem_iUnion.mp hβ
    exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨hm.1, hm.2.1⟩, hxβ⟩⟩
  have hcl : closure U ∩ VA ⊆ closure U₀ :=
    (isOpen_activeUnion hA).closure_inter.trans (closure_mono hN)
  have hc : closure U₀ = ⋃ β ∈ S, closure (eBall β.center β.radius) :=
    hS.closure_biUnion _
  have he : ∀ᵐ x ∂volume, ∀ β ∈ S, x ∈ closure (eBall β.center β.radius) →
      x ∈ eBall β.center β.radius :=
    (ae_ball_iff hS.countable).mpr fun β hβ =>
      (closure_eBall_ae (hU.1 β hβ.1).1).mono fun x hx => Iff.mp (Eq.to_iff hx)
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (isOpen_activeUnion hA).measurableSet] with
      x hx hxA
  apply propext
  constructor
  · intro hxU
    have h := hcl ⟨hxU, hxA⟩
    rw [hc] at h
    obtain ⟨β, hβ⟩ := mem_iUnion.mp h
    obtain ⟨hm, hxβ⟩ := mem_iUnion.mp hβ
    exact hsub (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hm, hx β hm hxβ⟩⟩)
  · intro hy
    exact subset_closure hy

end IsotropicDrift.Foundations.SweepCore
