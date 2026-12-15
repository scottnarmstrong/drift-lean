/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image

/-! # Covering a ball by open cubes of a given side

A closed interval of length `L` is covered by `⌊L/r⌋ + 1` open intervals of length `r`
(they may overlap).  Taking products, a closed sup-norm ball of radius `s` (hence every Euclidean
ball of radius `s`) is covered by `(⌊2s/r⌋ + 1)^d ≤ (2s/r + 1)^d` open cubes of side `r`.

The displayed statement of the module, with cubes `cube (r • k) r` on the aligned grid, is false for
closed balls (the grid points `r(k + 1/2)` are in no open grid cube), so the centers are free.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private lemma exists_fin_between {n : ℕ} (hn : 0 < n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ n) :
    ∃ k : Fin n, (k : ℝ) ≤ u ∧ u ≤ k + 1 := by
  rcases h1.lt_or_eq with h | h
  · refine ⟨⟨⌊u⌋₊, ?_⟩, Nat.floor_le h0, (Nat.lt_floor_add_one u).le⟩
    exact (Nat.floor_lt h0).mpr h
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · simp only [h]
      rw [Nat.cast_sub hn]
      simp
    · rw [h]
      simp only [Nat.cast_sub hn]
      simp

/-- The number of intervals used in dimension one. -/
private noncomputable def nIv (L r : ℝ) : ℕ := ⌊L / r⌋₊ + 1

/-- The centers of the intervals covering `[a, a + L]`. -/
private noncomputable def cen (a L r : ℝ) (k : Fin (nIv L r)) : ℝ :=
  a + ((k : ℝ) + 1 / 2) * (L / (nIv L r : ℝ))

private lemma nIv_pos (L r : ℝ) : 0 < nIv L r := Nat.succ_pos _

private lemma div_nIv_lt {L r : ℝ} (hr : 0 < r) : L / (nIv L r : ℝ) < r := by
  have hpos : (0 : ℝ) < nIv L r := by exact_mod_cast nIv_pos L r
  have h1 : L / r < (nIv L r : ℝ) := by
    simpa [nIv] using Nat.lt_floor_add_one (L / r)
  rw [div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hr] at h1
  linarith only [h1]

private lemma exists_cen {a L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc a (a + L)) :
    ∃ k : Fin (nIv L r), |y - cen a L r k| < r / 2 := by
  have hn : (0 : ℝ) < nIv L r := by exact_mod_cast nIv_pos L r
  set t := L / (nIv L r : ℝ) with ht
  have htr : t < r := div_nIv_lt hr
  have ht0 : 0 ≤ t := div_nonneg hL hn.le
  rcases ht0.eq_or_lt with h0 | hpos
  · have hL0 : L = 0 := by
      rcases (div_eq_zero_iff.mp h0.symm) with h | h
      · exact h
      · exact absurd h hn.ne'
    have hy' : y = a := le_antisymm (by linarith only [hy.2, hL0]) hy.1
    refine ⟨⟨0, nIv_pos L r⟩, ?_⟩
    simp only [cen, ← ht, ← h0, hy']
    simp only [mul_zero, add_zero, sub_self, abs_zero]
    positivity
  · have hu0 : 0 ≤ (y - a) / t := div_nonneg (sub_nonneg.mpr hy.1) ht0
    have hu1 : (y - a) / t ≤ (nIv L r : ℝ) := by
      rw [div_le_iff₀ hpos, ht, mul_div_cancel₀ _ hn.ne']
      linarith only [hy.2]
    obtain ⟨k, hk1, hk2⟩ := exists_fin_between (nIv_pos L r) hu0 hu1
    refine ⟨k, ?_⟩
    have e1 : (y - a) = ((y - a) / t) * t := by field_simp
    have hy1 : (k : ℝ) * t ≤ y - a := by
      rw [e1]; exact mul_le_mul_of_nonneg_right hk1 ht0
    have hy2 : y - a ≤ ((k : ℝ) + 1) * t := by
      rw [e1]; exact mul_le_mul_of_nonneg_right hk2 ht0
    have : |y - cen a L r k| ≤ t / 2 := by
      rw [abs_le]
      simp only [cen, ← ht]
      constructor <;> nlinarith only [hy1, hy2]
    linarith only [this, htr]

/-- A closed interval of length `L` is covered by `⌊L/r⌋ + 1` open intervals of length `r`. -/
theorem Icc_subset_iUnion_Ioo {a L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    ∃ c : Fin (⌊L / r⌋₊ + 1) → ℝ, Icc a (a + L) ⊆ ⋃ k, Ioo (c k - r / 2) (c k + r / 2) := by
  refine ⟨cen a L r, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := exists_cen hL hr hy
  rw [abs_lt] at hk
  exact mem_iUnion.mpr ⟨k, by constructor <;> linarith only [hk.1, hk.2]⟩

/-- **Cover of a sup-norm ball by open cubes.**  The closed ball of radius `s` (for the sup norm of
`Vec d`) is covered by at most `(⌊2s/r⌋ + 1)^d ≤ (2s/r + 1)^d` open cubes of side `r`. -/
theorem cover_ball_by_cubes (z : PDE.Vec d) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∃ F : Finset (PDE.Vec d), F.card ≤ (⌊2 * s / r⌋₊ + 1) ^ d ∧
      Metric.closedBall z s ⊆ ⋃ c ∈ F, cube c r := by
  classical
  have hL : 0 ≤ 2 * s := by positivity
  let c (i : Fin d) := cen (z i - s) (2 * s) r
  refine ⟨Finset.univ.image fun k : Fin d → Fin (nIv (2 * s) r) => fun i => c i (k i),
    ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact le_rfl
  · intro x hx
    have hxi (i : Fin d) : x i ∈ Icc (z i - s) (z i - s + 2 * s) := by
      have := (dist_le_pi_dist x z i).trans (Metric.mem_closedBall.mp hx)
      rw [Real.dist_eq, abs_le] at this
      constructor <;> linarith only [this.1, this.2]
    choose k hk using fun i => exists_cen hL hr (hxi i)
    refine mem_iUnion₂.mpr ⟨fun i => c i (k i), Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
    intro i _
    have := abs_lt.mp (hk i)
    constructor <;> linarith only [this.1, this.2]

/-- A Euclidean ball (closed, radius `ρ`) is covered by `(⌊2ρ/r⌋ + 1)^d` open cubes of side `r`. -/
theorem cover_euclidean_ball_by_cubes (z : PDE.Vec d) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) :
    ∃ F : Finset (PDE.Vec d), F.card ≤ (⌊2 * ρ / r⌋₊ + 1) ^ d ∧
      {x : PDE.Vec d | PDE.vecEuclideanNorm (x - z) ≤ ρ} ⊆ ⋃ c ∈ F, cube c r := by
  obtain ⟨F, hF, hsub⟩ := cover_ball_by_cubes z hr hρ
  refine ⟨F, hF, fun x hx => hsub ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hρ]
  intro i
  rw [Real.dist_eq]
  exact (PDE.abs_apply_le_vecEuclideanNorm (x - z) i).trans hx

/-- Paper count (a): a Euclidean ball of radius `ρ < 2r` (diameter `< 4r`) is covered by `4^d` open
cubes of side `r`. -/
theorem cover_euclidean_ball_by_four_pow (z : PDE.Vec d) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hρr : ρ < 2 * r) :
    ∃ F : Finset (PDE.Vec d), F.card ≤ 4 ^ d ∧
      {x : PDE.Vec d | PDE.vecEuclideanNorm (x - z) ≤ ρ} ⊆ ⋃ c ∈ F, cube c r := by
  obtain ⟨F, hF, hsub⟩ := cover_euclidean_ball_by_cubes z hr hρ
  refine ⟨F, hF.trans (Nat.pow_le_pow_left ?_ d), hsub⟩
  have : 2 * ρ / r < 4 := by rw [div_lt_iff₀ hr]; linarith only [hρr]
  have : ⌊2 * ρ / r⌋₊ < 4 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast this)
  omega

/-- Paper count (b): for `r ≤ s`, a Euclidean ball of radius `2s` is covered by `(5s/r)^d` open
cubes of side `r`. -/
theorem cover_euclidean_ball_by_five_pow (z : PDE.Vec d) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    ∃ F : Finset (PDE.Vec d), (F.card : ℝ) ≤ (5 * s / r) ^ d ∧
      {x : PDE.Vec d | PDE.vecEuclideanNorm (x - z) ≤ 2 * s} ⊆ ⋃ c ∈ F, cube c r := by
  have hs : 0 ≤ s := hr.le.trans hrs
  obtain ⟨F, hF, hsub⟩ := cover_euclidean_ball_by_cubes z hr (by positivity : 0 ≤ 2 * s)
  refine ⟨F, ?_, hsub⟩
  have h1 : (⌊2 * (2 * s) / r⌋₊ : ℝ) + 1 ≤ 5 * s / r := by
    have h2 := Nat.floor_le (by positivity : 0 ≤ 2 * (2 * s) / r)
    have h3 : 1 ≤ s / r := (one_le_div hr).mpr hrs
    have h4 : 2 * (2 * s) / r = 4 * (s / r) := by ring
    have h5 : 5 * s / r = 5 * (s / r) := by ring
    rw [h4] at h2 ⊢
    rw [h5]
    linarith only [h2, h3]
  calc (F.card : ℝ) ≤ (((⌊2 * (2 * s) / r⌋₊ + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hF
    _ ≤ _ := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h1 d

end IsotropicDrift.Foundations
