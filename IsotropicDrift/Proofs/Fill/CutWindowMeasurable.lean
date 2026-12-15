/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
import PDEFoundation.Geometry.EuclideanBall.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Measurable cut tests and exterior anchors

In an open window, inclusion of the entire moving closed ball is
an open condition on its center and positive radius. The exterior
anchor is a moving annulus intersected with a fixed open set.
-/

public section

open Set Filter MeasureTheory PDE
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_closedEBall_image (c : Vec d) {r : ℝ} (hr : 0 < r) :
    closedEBall c r = (fun x : Vec d => c + r • x) '' euclideanClosedBall 0 1 := by
  ext x
  constructor
  · intro hx
    change vecEuclideanNorm (x - c) ≤ r at hx
    refine ⟨r⁻¹ • (x - c), ?_, ?_⟩
    · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
      rw [sub_zero, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hx)
    · change c + r • (r⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_comm c, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    have hn := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mp hy
    rw [sub_zero] at hn
    change vecEuclideanNorm (c + r • y - c) ≤ r
    rw [add_comm c, add_sub_cancel_right, vecEuclideanNorm_smul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hn

/-- The kept-ball condition is measurable for measurable center and
positive-radius inputs into a fixed open window. -/
theorem measurableSet_fill_closedEBall_subset {X : Type*} [MeasurableSpace X]
    (c : X → Vec d) (r : X → ℝ) (hc : Measurable c) (hr : Measurable r)
    (hpos : ∀ a, 0 < r a) {U : Set (Vec d)} (hU : IsOpen U) :
    MeasurableSet {a | closedEBall (c a) (r a) ⊆ U} := by
  let B := euclideanClosedBall (0 : Vec d) 1
  let K := {p : Vec d × ℝ | ∀ x ∈ B, p.1 + p.2 • x ∈ U}
  have hK : IsOpen K := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    have hB : IsCompact B := isCompact_euclideanClosedBall _ zero_le_one
    exact hB.eventually_forall_of_forall_eventually fun x hx => by
      have h : Continuous (fun q : (Vec d × ℝ) × Vec d => q.1.1 + q.1.2 • q.2) :=
        continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd)
      exact h.continuousAt.eventually_mem (hU.mem_nhds (hp x hx))
  have he : {a | closedEBall (c a) (r a) ⊆ U} = (fun a => (c a, r a)) ⁻¹' K := by
    ext a
    change closedEBall (c a) (r a) ⊆ U ↔ ∀ x ∈ B, c a + r a • x ∈ U
    rw [fill_closedEBall_image (c a) (hpos a), image_subset_iff]
    rfl
  rw [he]
  exact (hc.prodMk hr) hK.measurableSet

/-- Membership of the exterior anchor is measurable jointly in the
sampling annulus and evaluation point, for a fixed open window. -/
theorem measurableSet_fill_exterior_anchor {X : Type*} [MeasurableSpace X]
    (c : X → Vec d) (a b : X → ℝ) (hc : Measurable c) (ha : Measurable a) (hb : Measurable b)
    (U : Set (Vec d)) :
    MeasurableSet {p : X × Vec d | p.2 ∈ eAnnulus (c p.1) (a p.1) (b p.1) \ closure U} := by
  have hm : Measurable (fun p : X × Vec d => vecEuclideanNorm (p.2 - c p.1)) :=
    continuous_vecEuclideanNorm.measurable.comp (measurable_snd.sub (hc.comp measurable_fst))
  exact ((measurableSet_lt (ha.comp measurable_fst) hm).inter
    (measurableSet_lt hm (hb.comp measurable_fst))).diff (measurable_snd isClosed_closure.measurableSet)

end IsotropicDrift.Construction

end
