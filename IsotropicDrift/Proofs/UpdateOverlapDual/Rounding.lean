/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest

/-!
# Moving a point towards the centre and rounding it to the net

Section 11: "Moving `x ∈ V₂` towards `z₀` by `d S/l²` and rounding gives a point of
`𝒩(z₀, S) ∩ B_{2S}(z₀)`". Here `𝒩(z₀, S) = z₀ + S (2⌈l²⌉ + 1)^{-1} ℤ^d` is `latticeNet`
and the moved and rounded point is within `2 d S / l²` of `x`. (The paper moves by `√d S/l²`;
the weaker constant `d` is what the coordinatewise rounding gives and is harmless.)
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction PDE

namespace IsotropicDrift.UpdateOverlapDual

variable {d : ℕ}

/-- The point of the net nearest to `y`, coordinatewise: within `d h / 2` of `y`. -/
theorem exists_net_near (z₀ : Fin d → ℤ) {h : ℝ} (hh : 0 < h) (y : Vec d) :
    ∃ k : Fin d → ℤ, vecEuclideanNorm (y - (latticePoint z₀ + h • latticePoint k)) ≤ d * h / 2 := by
  refine ⟨fun i => round ((y i - latticePoint z₀ i) / h), ?_⟩
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  calc ∑ i, |(y - (latticePoint z₀ + h • latticePoint (fun i => round ((y i - latticePoint z₀ i) / h)))) i|
      ≤ ∑ _i : Fin d, h / 2 := Finset.sum_le_sum fun i _ => ?_
    _ = d * h / 2 := by simp [Finset.sum_const]; ring
  have hr := abs_sub_round ((y i - latticePoint z₀ i) / h)
  have : (y - (latticePoint z₀ + h • latticePoint (fun i => round ((y i - latticePoint z₀ i) / h)))) i
      = h * ((y i - latticePoint z₀ i) / h - (round ((y i - latticePoint z₀ i) / h) : ℝ)) := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint]
    field_simp
    ring
  rw [this, abs_mul, abs_of_pos hh]
  nlinarith [hr, hh]

/-- **Moving and rounding** (Section 11). For `l² ≥ d`, a point `x` of `B_{2S}(z₀)` is within
`2 d S / l²` of a point of `𝒩(z₀, S) ∩ B_{2S}(z₀)`. -/
theorem exists_net_point {S l : ℝ} (hS : 0 < S) (hl : (d : ℝ) ≤ l ^ 2) (hd : 1 ≤ d)
    (z₀ : Fin d → ℤ) {x : Vec d} (hx : vecEuclideanNorm (x - latticePoint z₀) < 2 * S) :
    ∃ x' ∈ latticeNet (latticePoint z₀) S l, vecEuclideanNorm (x' - latticePoint z₀) < 2 * S ∧
      vecEuclideanNorm (x - x') ≤ 2 * (d * S / l ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl2 : 0 < l ^ 2 := by linarith
  set m : ℝ := d * S / l ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hmS : m ≤ S := by
    rw [hm, div_le_iff₀ hl2]; nlinarith
  set h : ℝ := S / (2 * (⌈l ^ 2⌉₊ : ℝ) + 1) with hh
  have hceil : l ^ 2 ≤ (⌈l ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hden : 0 < 2 * (⌈l ^ 2⌉₊ : ℝ) + 1 := by linarith
  have hh0 : 0 < h := by positivity
  have hh2 : h ≤ S / (2 * l ^ 2) :=
    div_le_div_of_nonneg_left hS.le (by positivity) (by linarith)
  have hherr : (d : ℝ) * h / 2 ≤ m / 4 := by
    have : (d : ℝ) * h / 2 ≤ (d : ℝ) * (S / (2 * l ^ 2)) / 2 := by gcongr
    refine this.trans_eq ?_
    rw [hm]; field_simp; ring
  -- the moved point
  set r : ℝ := vecEuclideanNorm (x - latticePoint z₀) with hr
  have hr0 : 0 ≤ r := vecEuclideanNorm_nonneg _
  obtain ⟨y, hy1, hy2⟩ : ∃ y : Vec d, vecEuclideanNorm (x - y) ≤ m ∧
      vecEuclideanNorm (y - latticePoint z₀) < 2 * S - 3 * m / 4 + 0 * m := by
    by_cases hrm : r ≤ m
    · refine ⟨latticePoint z₀, ?_, ?_⟩
      · exact hrm
      · rw [sub_self]
        have : vecEuclideanNorm (0 : Vec d) = 0 := by
          simp [vecEuclideanNorm, vecNormSq, vecDot]
        rw [this]; linarith
    · have hrpos : 0 < r := hm0.trans (not_le.mp hrm)
      refine ⟨latticePoint z₀ + (1 - m / r) • (x - latticePoint z₀), ?_, ?_⟩
      · have e : x - (latticePoint z₀ + (1 - m / r) • (x - latticePoint z₀)) =
            (m / r) • (x - latticePoint z₀) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e, vecEuclideanNorm_smul, abs_of_pos (by positivity), ← hr]
        field_simp; exact le_rfl
      · have e : latticePoint z₀ + (1 - m / r) • (x - latticePoint z₀) - latticePoint z₀ =
            (1 - m / r) • (x - latticePoint z₀) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hc : 0 ≤ 1 - m / r := by
          rw [sub_nonneg, div_le_one hrpos]; exact (not_le.mp hrm).le
        rw [e, vecEuclideanNorm_smul, abs_of_nonneg hc, ← hr]
        have : (1 - m / r) * r = r - m := by field_simp
        rw [this]
        linarith
  obtain ⟨k, hk⟩ := exists_net_near z₀ hh0 y
  refine ⟨latticePoint z₀ + h • latticePoint k, ⟨k, rfl⟩, ?_, ?_⟩
  · have h1 := vecEuclideanNorm_add_le (y - latticePoint z₀)
      (latticePoint z₀ + h • latticePoint k - y)
    rw [show y - latticePoint z₀ + (latticePoint z₀ + h • latticePoint k - y) =
      latticePoint z₀ + h • latticePoint k - latticePoint z₀ by abel] at h1
    rw [vecEuclideanNorm_sub_comm (latticePoint z₀ + h • latticePoint k) y] at h1
    linarith
  · have h1 := vecEuclideanNorm_add_le (x - y) (y - (latticePoint z₀ + h • latticePoint k))
    rw [show x - y + (y - (latticePoint z₀ + h • latticePoint k)) =
      x - (latticePoint z₀ + h • latticePoint k) by abel] at h1
    linarith

end IsotropicDrift.UpdateOverlapDual

end
