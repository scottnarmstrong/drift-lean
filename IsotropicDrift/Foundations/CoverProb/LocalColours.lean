/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
public import Mathlib.Data.Int.ModEq
import IsotropicDrift.Foundations.CoverProb.Marks
import Mathlib.Data.Fintype.Pi

/-!
# The determining regions of the residue classes

The geometric separation used for marked boxes and signed increments in
Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory ProbabilityTheory

private theorem lattice_dist {d : ℕ} {l : ℤ} (hl : 0 ≤ l)
    {x y : Fin d → ℤ} (hne : x ≠ y) (hmod : ∀ j, x j ≡ y j [ZMOD l])
    {H : ℝ} (hH : 0 ≤ H) :
    (l : ℝ) * H ≤ dist (fun j : Fin d => H * (x j : ℝ)) (fun j => H * (y j : ℝ)) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨b, hb⟩ := (hmod j).dvd
  have hb₀ : b ≠ 0 := by
    intro hh
    apply hj
    rw [hh, mul_zero] at hb
    exact (sub_eq_zero.mp hb).symm
  have h : l ≤ |y j - x j| := by
    rw [hb, abs_mul, abs_of_nonneg hl]
    exact le_mul_of_one_le_right hl (Int.one_le_abs hb₀)
  calc
    _ ≤ H * |(y j : ℝ) - (x j : ℝ)| := by
      rw [mul_comm (l : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hH
    _ = dist (H * (x j : ℝ)) (H * (y j : ℝ)) := by
      rw [dist_comm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hH]
    _ ≤ _ := dist_le_pi_dist (X := fun _ : Fin d => ℝ)
      (fun k => H * (x k : ℝ)) (fun k => H * (y k : ℝ)) j

private theorem sep_balls {d : ℕ} {r R : ℝ} {z w : PDE.Vec d}
    (hd : r + 2 * R ≤ dist z w) :
    ∀ x ∈ Metric.ball z R, ∀ y ∈ Metric.ball w R, r ≤ dist x y := by
  intro x hx y hy
  have h := dist_triangle4 z x y w
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp hy
  rw [dist_comm z x] at h
  linarith only [h, hx', hy', hd]

/-- Actual determining windows for a single class modulo four, as in
Section 15. The window is the H1 neighbourhood of the box, using
H1 at Section 3. The bound 27 r < 3 H is the separation in Section 15. -/
theorem iIndepSet_box_marks {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {η α : ℝ} (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs)
    (m : ℕ) (H : ℝ) (hH : 27 * (3 : ℝ)^m < 3 * H)
    (z : ι → Fin d → ℤ) (hz : Function.Injective z)
    (hcolour : ∀ i j k, z i k ≡ z j k [ZMOD 4])
    (M : ι → Set Ω)
    (hlocal : ∀ i, MeasurableSet[fieldSigma a bs m
      (Metric.ball (fun k => H * (z i k : ℝ)) (H / 2 + 13 * (3 : ℝ)^m))] (M i)) :
    iIndepSet M P := by
  have hp : 0 < (3 : ℝ)^m := by positivity
  have hH' : 0 ≤ H := by linarith only [hH, hp]
  refine iIndepSet_marks henv hscale m (fun i =>
    Metric.ball (fun k => H * (z i k : ℝ)) (H / 2 + 13 * (3 : ℝ)^m))
    (fun _ => Metric.isOpen_ball) (r := 3 * H - 26 * (3 : ℝ)^m)
    (by linarith only [hH]) ?_ M hlocal
  intro i j hij
  apply sep_balls
  have h := lattice_dist (by decide : (0 : ℤ) ≤ 4) (fun hh => hij (hz hh)) (hcolour i j) hH'
  push_cast at h
  linarith only [h]

/-- A stage increment class modulo 27 r, with r = 3^m, is independent.
Its determining window has radius 12 r + 1 by H1 (Section 3)
as used in Section 15. -/
theorem iIndepFun_block_increments {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {η α : ℝ} (hscale : ScaleDecomposition P 1 η α a bs)
    (m : ℕ) (hm : 0 < m) (z : ι → Fin d → ℤ) (hz : Function.Injective z)
    (hcolour : ∀ i j k, z i k ≡ z j k [ZMOD 27 * (3 : ℤ)^m])
    (Y : ι → Ω → ℝ)
    (hlocal : ∀ i, Measurable[fieldSigma a bs m
      (Metric.ball (fun k => (z i k : ℝ)) (12 * (3 : ℝ)^m + 1))] (Y i)) :
    iIndepFun Y P := by
  have hp : 1 < (3 : ℝ)^m := one_lt_pow₀ (by norm_num) hm.ne'
  refine Foundations.iIndepFun_fieldSigma hscale m
    (r := 3 * (3 : ℝ)^m - 2) (by linarith only [hp])
    (fun i => Metric.ball (fun k => (z i k : ℝ)) (12 * (3 : ℝ)^m + 1))
    (fun _ => Metric.isOpen_ball) ?_ hlocal
  intro i j hij
  apply sep_balls
  have h := lattice_dist (by positivity : 0 ≤ 27 * (3 : ℤ)^m)
    (fun hh => hij (hz hh)) (hcolour i j) (H := 1) (by norm_num)
  push_cast at h
  simp only [mul_one, one_mul] at h
  linarith only [h]

end IsotropicDrift.CoverProb
