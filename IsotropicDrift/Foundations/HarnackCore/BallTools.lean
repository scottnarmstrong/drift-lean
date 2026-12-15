/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Measure.BallVolume

/-!
# Native balls for the adjoint estimates

The ball convention of Section 9, and compact containment for
the local Sobolev estimate at Section 9.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

variable {d : ℕ}

/-- The `Frozen` ball is the native round Sobolev domain at positive radius. -/
theorem eBall_eq_euclideanBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall x r = euclideanBall x r :=
  Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

theorem eBall_mono_radius (x : Vec d) {r R : ℝ} (h : r ≤ R) :
    eBall x r ⊆ eBall x R := fun _ hmem => lt_of_lt_of_le hmem h

theorem isOpen_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : IsOpen (eBall x r) := by
  rw [eBall_eq_euclideanBall x hr]
  exact isOpen_euclideanBall _ _

theorem volume_eBall_ne_top (x : Vec d) {r : ℝ} (hr : 0 < r) : volume (eBall x r) ≠ ⊤ := by
  rw [eBall_eq_euclideanBall x hr]
  exact volume_euclideanBall_ne_top x hr.le

theorem volume_eBall_pos (x : Vec d) {r : ℝ} (hr : 0 < r) : 0 < volume (eBall x r) := by
  rw [eBall_eq_euclideanBall x hr]
  exact volume_euclideanBall_pos x hr

theorem eBall_closure_compact (x : Vec d) {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (eBall x r)) := by
  rw [eBall_eq_euclideanBall x hr]
  exact (isCompact_euclideanClosedBall x hr.le).of_isClosed_subset isClosed_closure
    (closure_minimal (euclideanBall_subset_euclideanClosedBall x r) (isClosed_euclideanClosedBall x r))

theorem eBall_closure_subset (x : Vec d) {r R : ℝ} (hr : 0 < r) (h : r < R) :
    closure (eBall x r) ⊆ eBall x R := by
  rw [eBall_eq_euclideanBall x hr, eBall_eq_euclideanBall x (hr.trans h)]
  exact (closure_minimal (euclideanBall_subset_euclideanClosedBall x r)
    (isClosed_euclideanClosedBall x r)).trans (euclideanClosedBall_subset_euclideanBall hr.le h)

end IsotropicDrift.Foundations.HarnackCore

end
