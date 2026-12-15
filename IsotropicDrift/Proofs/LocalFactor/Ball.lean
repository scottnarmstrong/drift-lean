/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.Cube
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.BallVolume

/-!
# The ball `B_z = B_{√d}(z)` of Proposition `p.factor` (Section 15)

Elementary geometry of the unit-size ball: it is a bounded preconnected open set of positive
volume, its volume does not depend on the lattice point, and it lies in the triadic cube of side
`3^d` centred at the lattice point.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.LocalFactor

variable {d : ℕ}

/-- The radius `√d` is positive. -/
theorem localFactor_radius_pos (hd : 3 ≤ d) : 0 < Real.sqrt d :=
  Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))

/-- The paper's ball is the round Euclidean ball of `PDEFoundation`. -/
theorem localFactor_eBall_eq (x : Vec d) {r : ℝ} (hr : 0 < r) : eBall x r = euclideanBall x r := by
  ext y
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
  rfl

theorem localFactor_mem_eBall {x y : Vec d} {r : ℝ} :
    y ∈ eBall x r ↔ vecEuclideanNorm (y - x) < r :=
  Iff.rfl

/-- Concentric balls are nested. -/
theorem localFactor_eBall_mono (x : Vec d) {r s : ℝ} (h : r ≤ s) : eBall x r ⊆ eBall x s :=
  fun _ hy => localFactor_mem_eBall.mpr (lt_of_lt_of_le (localFactor_mem_eBall.mp hy) h)

theorem localFactor_isOpen_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : IsOpen (eBall x r) := by
  rw [localFactor_eBall_eq x hr]
  exact isOpen_euclideanBall x r

theorem localFactor_isBounded_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (eBall x r) := by
  rw [localFactor_eBall_eq x hr]
  exact Metric.isBounded_ball.subset (euclideanBall_subset_supBall hr)

theorem localFactor_isPreconnected_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (eBall x r) := by
  rw [localFactor_eBall_eq x hr]
  exact (isOpenBoundedConvexDomain_euclideanBall x hr).convex.isPreconnected

theorem localFactor_center_mem_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  rw [localFactor_eBall_eq x hr]
  exact center_mem_euclideanBall x hr

theorem localFactor_volume_eBall_pos (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (eBall x r) ≠ 0 :=
  ((localFactor_isOpen_eBall x hr).measure_pos volume
    ⟨x, localFactor_center_mem_eBall x hr⟩).ne'

/-- The volume of the ball is translation invariant. -/
theorem localFactor_volume_eBall (x : Vec d) (r : ℝ) :
    volume (eBall x r) = volume (eBall (0 : Vec d) r) := by
  have h : eBall x r = (fun y => y - x) ⁻¹' eBall (0 : Vec d) r := by
    ext y
    change vecEuclideanNorm (y - x) < r ↔ vecEuclideanNorm (y - x - 0) < r
    rw [sub_zero]
  rw [h]
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right volume (-x) _

/-- `B_z` lies in the triadic cube of side `3^d` centred at `z`. -/
theorem localFactor_eBall_subset_cube (hd : 3 ≤ d) (x : Vec d) :
    eBall x (Real.sqrt d) ⊆ cube x ((3 : ℝ) ^ d) := by
  intro y hy
  have hsqrt : Real.sqrt d ≤ d := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h1]) h1)
      _ = d := Real.sqrt_sq (by positivity)
  have h3 : 2 * (d : ℝ) ≤ (3 : ℝ) ^ d := by
    have h : 1 + (d : ℝ) * 2 ≤ (1 + 2 : ℝ) ^ d :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) d
    norm_num at h
    linarith only [h]
  refine mem_univ_pi.mpr fun i => ?_
  have h : |(y - x) i| < (3 : ℝ) ^ d / 2 :=
    (abs_apply_le_vecEuclideanNorm (y - x) i).trans_lt
      (lt_of_lt_of_le hy (by linarith only [hsqrt, h3]))
  rw [Pi.sub_apply, abs_lt] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- A compact exhaustion of the ball by concentric closed balls. -/
@[expose] def localFactorCore (x : Vec d) (r : ℝ) (n : ℕ) : Set (Vec d) :=
  {y | vecEuclideanNorm (y - x) ≤ r * (1 - 1 / ((n : ℝ) + 2))}

theorem localFactor_continuous_dist (x : Vec d) :
    Continuous (fun y : Vec d => vecEuclideanNorm (y - x)) := by
  unfold vecEuclideanNorm vecNormSq vecDot
  fun_prop

theorem localFactor_isClosed_core (x : Vec d) (r : ℝ) (n : ℕ) :
    IsClosed (localFactorCore x r n) :=
  isClosed_le (localFactor_continuous_dist x) continuous_const

theorem localFactor_core_subset (x : Vec d) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    localFactorCore x r n ⊆ eBall x r := by
  intro y hy
  rw [localFactorCore, mem_ofPred_eq] at hy
  exact lt_of_le_of_lt hy (mul_lt_of_lt_one_right hr (sub_lt_self 1 (by positivity)))

theorem localFactor_isCompact_core (x : Vec d) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsCompact (localFactorCore x r n) :=
  Metric.isCompact_of_isClosed_isBounded (localFactor_isClosed_core x r n)
    ((localFactor_isBounded_eBall x hr).subset (localFactor_core_subset x hr n))

/-- Every point of the ball lies in all but finitely many of the cores. -/
theorem localFactor_eventually_mem_core (x : Vec d) {r : ℝ} {y : Vec d}
    (hy : y ∈ eBall x r) : ∀ᶠ n in Filter.atTop, y ∈ localFactorCore x r n := by
  have h : Filter.Tendsto (fun n : ℕ => r * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop
      (nhds (r * (1 - 0))) := by
    refine (Filter.Tendsto.const_sub 1 ?_).const_mul r
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  rw [sub_zero, mul_one] at h
  exact (h.eventually_const_lt hy).mono fun n hn => hn.le

end IsotropicDrift.LocalFactor
