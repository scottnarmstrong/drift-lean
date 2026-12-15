/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.ConvexSegment
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stable star-shaped patches for crescent energy

In Section 4 of an earlier version, the normalized physical crescent has
quadratic wall inequalities close to those of an orthant shell. At an
incident corner, moving along a common inward direction creates linear
slack. The slack dominates the quadratic error of a short segment.
-/

public section

open PDE Filter Set Metric Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {ι α : Type*} [TopologicalSpace α]

private theorem eventually_square_lt_of_hasDerivAt {f : ℝ → ℝ} {a K : ℝ}
    (hf : HasDerivAt f a 0) (h0 : 0 ≤ f 0) (ha : f 0 = 0 → 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t ^ 2 < f t := by
  by_cases hz : f 0 = 0
  · have hlin : Tendsto (fun t : ℝ => K * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => K * t) := by fun_prop
      have hh : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) := hc.continuousAt
      rw [mul_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    have hquot := hf.tendsto_slope_zero_right
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t < t⁻¹ * f t := by
      simpa only [zero_add, hz, sub_zero, smul_eq_mul] using hlin.eventually_lt hquot (ha hz)
    filter_upwards [hlt, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht hpos
    have hpos' : 0 < t := hpos
    have h' : K * t < f t / t := by rw [div_eq_mul_inv, mul_comm (f t)]; exact ht
    have h := (lt_div_iff₀ hpos').mp h'
    simpa only [pow_two, ← mul_assoc] using h
  · have hpos := lt_of_le_of_ne h0 (Ne.symm hz)
    have hq : Tendsto (fun t : ℝ => K * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => K * t ^ 2) := by fun_prop
      have hh : Tendsto (fun t : ℝ => K * t ^ 2) (𝓝 0) (𝓝 (K * (0 : ℝ) ^ 2)) :=
        hc.continuousAt
      rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    exact hq.eventually_lt hf.continuousAt.continuousWithinAt hpos

/-- At a transverse point of the closed reference domain there is a fixed
ball containing a core with uniform slack for every nearby parameter. -/
theorem exists_stable_cap_core [Finite ι] {g : α → ι → Vec d → ℝ} {a₀ : α} {x e : Vec d}
    {K : ℝ}
    (hg : ∀ i, Continuous fun z : α × Vec d => g z.1 i z.2)
    (hg' : ∀ i, DifferentiableAt ℝ (g a₀ i) x)
    (hx : ∀ i, 0 ≤ g a₀ i x)
    (he : ∀ i, g a₀ i x = 0 → 0 < fderiv ℝ (g a₀ i) x e) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : Set (Vec d), IsOpen B ∧ B.Nonempty ∧ B ⊆ ball x r ∧
      ∀ᶠ a in 𝓝 a₀, ∀ y ∈ B, ∀ i, K * (2 * r) ^ 2 < g a i y := by
  have hderiv (i : ι) : HasDerivAt (fun t : ℝ => g a₀ i (x + t • e))
      (fderiv ℝ (g a₀ i) x e) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
    have h : HasFDerivAt (g a₀ i) (fderiv ℝ (g a₀ i) x) (x + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (hg' i).hasFDerivAt
    change HasDerivAt (g a₀ i ∘ (fun t : ℝ => x + t • e)) (fderiv ℝ (g a₀ i) x e) 0
    exact h.comp_hasDerivAt 0 hl
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      (K * (4 * (‖e‖ + 1)) ^ 2) * t ^ 2 < g a₀ i (x + t • e) := by
    exact eventually_all.2 fun i => eventually_square_lt_of_hasDerivAt (hderiv i)
      (by simpa only [zero_smul, add_zero] using hx i)
      (fun h => he i (by simpa only [zero_smul, add_zero] using h))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hst⟩ := (hpos.and hs).exists
  let r := 2 * (‖e‖ + 1) * t
  let y := x + t • e
  have hr : 0 < r := by dsimp only [r]; positivity
  have hy : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show y - x = t • e by simp [y], norm_smul, Real.norm_of_nonneg ht.le]
    change t * ‖e‖ < 2 * (‖e‖ + 1) * t
    nlinarith only [ht, mul_nonneg ht.le (norm_nonneg e)]
  have hmargin (i : ι) : K * (2 * r) ^ 2 < g a₀ i y := by
    convert hst i using 1
    dsimp only [r]
    ring
  have hjoint : ∀ᶠ z : α × Vec d in 𝓝 (a₀, y),
      ∀ i, K * (2 * r) ^ 2 < g z.1 i z.2 :=
    eventually_all.2 fun i => (hg i).continuousAt.eventually (eventually_gt_nhds (hmargin i))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hjoint
  obtain ⟨A, hA, B, hB, hab⟩ := hjoint
  obtain ⟨C, hCB, hCo, hyC⟩ := _root_.mem_nhds_iff.mp (show {z | B z} ∈ 𝓝 y from hB)
  refine ⟨r, hr, C ∩ ball x r, hCo.inter isOpen_ball, ⟨y, hyC, hy⟩, inter_subset_right, ?_⟩
  exact hA.mono fun a ha z hz i => hab ha (hCB hz.1) i

/-- A patch is star-shaped about any core with enough wall slack to dominate
the quadratic segment defect. All distances here use the coordinate Pi norm. -/
theorem segmentBlend_mem_cap_of_quadratic_defect
    {g : ι → Vec d → ℝ} {K r : ℝ} (hK : 0 ≤ K) {z x y : Vec d}
    (hdefect : ∀ i v w, ∀ t ∈ Icc (0 : ℝ) 1,
      t * g i v + (1 - t) * g i w - K * t * (1 - t) * dist v w ^ 2 ≤
        g i (segmentBlend v t w))
    (hx : x ∈ {v | ∀ i, 0 < g i v} ∩ ball z r)
    (hy : y ∈ ball z r) (hy' : ∀ i, K * (2 * r) ^ 2 < g i y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segmentBlend x t y ∈ {v | ∀ i, 0 < g i v} ∩ ball z r := by
  have hxball : dist x z < r := hx.2
  have hyball : dist y z < r := hy
  have hdist : dist x y ≤ 2 * r := by
    have h := dist_triangle_right x y z
    linarith
  have hds : dist x y ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨fun i => ?_, ?_⟩
  · have hyt : 0 < g i y - K * t * dist x y ^ 2 := by
      apply sub_pos.mpr
      refine (le_trans ?_ (mul_le_mul_of_nonneg_left hds hK)).trans_lt (hy' i)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK ht.2)
        (sq_nonneg _)
    have hxt := hx.1 i
    have h := hdefect i x y t ht
    rcases ht.2.eq_or_lt with h0 | h0
    · subst t
      linarith
    · have hp := mul_pos (sub_pos.mpr h0) hyt
      have hnn := mul_nonneg ht.1 hxt.le
      linarith only [h, hp, hnn]
  · rw [segmentBlend_eq_smul_add]
    have hxb : x ∈ ball z r := hx.2
    have hs : (1 - t) + t = 1 := sub_add_cancel _ _
    have hconv : Convex ℝ (ball z r) := convex_ball z r
    exact hconv hy hxb ht' ht.1 hs

end IsotropicDrift.Foundations.Neumann
