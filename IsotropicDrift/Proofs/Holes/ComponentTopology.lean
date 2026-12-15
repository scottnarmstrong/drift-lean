/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Attached
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Convex.Topology

/-!
# Connected components of unions of Euclidean balls
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem mem_ballsUnion_iff {Bs : Set (LBall d)} {x : PDE.Vec d} :
    x ∈ ballsUnion Bs ↔ ∃ B ∈ Bs, x ∈ B.ball := by
  simp only [ballsUnion, mem_iUnion, exists_prop]

theorem component_subset {W D : Set (PDE.Vec d)} (hD : D ∈ components W) :
    D ⊆ W := by
  obtain ⟨x, _, rfl⟩ := hD
  exact connectedComponentIn_subset W x

theorem component_nonempty {W D : Set (PDE.Vec d)} (hD : D ∈ components W) :
    D.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hD
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem component_eq_at {W D : Set (PDE.Vec d)} (hD : D ∈ components W)
    {x : PDE.Vec d} (hx : x ∈ D) : connectedComponentIn W x = D := by
  obtain ⟨y, _, rfl⟩ := hD
  exact (connectedComponentIn_eq hx).symm

theorem preconnected_subset_component {W D T : Set (PDE.Vec d)}
    (hD : D ∈ components W) (hT : IsPreconnected T) (hTW : T ⊆ W)
    {x : PDE.Vec d} (hxT : x ∈ T) (hxD : x ∈ D) : T ⊆ D := by
  rw [← component_eq_at hD hxD]
  exact hT.subset_connectedComponentIn hxT hTW

theorem component_preconnected {W D : Set (PDE.Vec d)} (hD : D ∈ components W) :
    IsPreconnected D := by
  obtain ⟨x, _, rfl⟩ := hD
  exact isPreconnected_connectedComponentIn

theorem eBall_preconnected (x : PDE.Vec d) (r : ℝ) : IsPreconnected (eBall x r) := by
  by_cases hr : 0 < r
  · rw [show eBall x r = PDE.euclideanBall x r from
      Set.ext fun _ => (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm]
    exact (PDE.convex_euclideanBall x r).isPreconnected
  · rw [show eBall x r = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      hr ((PDE.vecEuclideanNorm_nonneg (y - x)).trans_lt hy)]
    exact isPreconnected_empty

theorem eBall_center_mem {x : PDE.Vec d} {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change PDE.vecEuclideanNorm (x - x) < r
  rw [sub_self]
  simpa [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq] using hr

theorem eBall_mono_radius (x : PDE.Vec d) {a b : ℝ} (h : a ≤ b) :
    eBall x a ⊆ eBall x b := fun _ hx => lt_of_lt_of_le hx h

theorem eBall_isOpen (x : PDE.Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt ((PDE.continuous_vecEuclideanNorm (d := d)).comp
    (continuous_id.sub continuous_const)) continuous_const

theorem euclidean_dist_triangle (x y z : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - z) ≤
      PDE.vecEuclideanNorm (x - y) + PDE.vecEuclideanNorm (y - z) := by
  conv_lhs => rw [← sub_add_sub_cancel x y z]
  exact PDE.vecEuclideanNorm_add_le _ _

end IsotropicDrift.Construction

end
