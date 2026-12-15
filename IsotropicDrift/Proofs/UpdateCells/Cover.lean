/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.Ch4.LipschitzWeak

/-!
# Covering the cube `3W/2` by balls of radius `H/5`

The covering used for `e.upd.energy` (Section 11).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- A Euclidean ball lies in the cube of side at least twice its radius. -/
theorem eBall_subset_cube (y : Vec d) {r s : ℝ} (h : 2 * r ≤ s) :
    eBall y r ⊆ cube y s := by
  intro x hx
  change vecEuclideanNorm (x - y) < r at hx
  refine mem_univ_pi.mpr fun i => ?_
  have hi : |x i - y i| < r := by
    refine lt_of_le_of_lt ?_ hx
    exact (norm_le_pi_norm (x - y) i).trans (norm_le_vecEuclideanNorm _)
  obtain ⟨h1, h2⟩ := abs_lt.mp hi
  exact ⟨by linarith only [h1, h], by linarith only [h2, h]⟩

/-- The volume of the open cube of side `s`. -/
theorem volume_cube_le (y : Vec d) {s : ℝ} (hs : 0 ≤ s) :
    volume (cube y s) = ENNReal.ofReal (s ^ d) := by
  have e : cube y s = Set.pi univ fun i => Ioo (y i - s / 2) (y i + s / 2) := rfl
  rw [e, volume_pi_pi]
  have hside (i : Fin d) : y i + s / 2 - (y i - s / 2) = s := by ring
  simp only [Real.volume_Ioo, hside]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hs]

/-- The grid of `(8d+1)^d` centres of the balls covering `3W/2`. -/
@[expose] noncomputable def gridPoint (xW : Vec d) (H : ℝ) (k : Fin d → Fin (8 * d + 1)) : Vec d :=
  fun i => xW i + 3 / 4 * H * ((((k i : ℕ) : ℝ) - (4 * d : ℕ)) / (4 * d : ℕ))

/-- The closed balls of radius `H/5` about the grid points cover `3W/2`. -/
theorem exists_gridPoint (hd : 0 < d) (xW : Vec d) {H : ℝ} (hH : 0 < H) {x : Vec d}
    (hx : x ∈ cube xW (3 / 2 * H)) :
    ∃ k : Fin d → Fin (8 * d + 1), x ∈ closedEBall (gridPoint xW H k) (H / 5) := by
  have hM : (0 : ℝ) < (4 * d : ℕ) := by exact_mod_cast (show 0 < 4 * d by omega)
  let t : Fin d → ℝ := fun i => (x i - xW i) / (3 / 4 * H)
  have ht (i : Fin d) : -1 < t i ∧ t i < 1 := by
    obtain ⟨hl, hr⟩ := mem_univ_pi.mp hx i
    have h34 : (0 : ℝ) < 3 / 4 * H := by positivity
    constructor
    · rw [lt_div_iff₀ h34]
      linarith only [hl]
    · rw [div_lt_iff₀ h34]
      linarith only [hr]
  let j : Fin d → ℤ := fun i => ⌊t i * (4 * d : ℕ)⌋ + (4 * d : ℕ)
  have hj (i : Fin d) : 0 ≤ j i ∧ j i < (8 * d + 1 : ℕ) := by
    have h1 : -((4 * d : ℕ) : ℤ) ≤ ⌊t i * (4 * d : ℕ)⌋ := by
      refine Int.le_floor.mpr ?_
      have := mul_lt_mul_of_pos_right (ht i).1 hM
      push_cast at this ⊢
      linarith only [this]
    have h2 : ⌊t i * (4 * d : ℕ)⌋ < ((4 * d : ℕ) : ℤ) := by
      refine Int.floor_lt.mpr ?_
      have := mul_lt_mul_of_pos_right (ht i).2 hM
      push_cast at this ⊢
      linarith only [this]
    constructor
    · dsimp only [j]
      omega
    · dsimp only [j]
      omega
  let k : Fin d → Fin (8 * d + 1) := fun i =>
    ⟨(j i).toNat, by
      have := hj i
      omega⟩
  refine ⟨k, ?_⟩
  have hk (i : Fin d) : (((k i : ℕ) : ℝ) - (4 * d : ℕ)) = (⌊t i * (4 * d : ℕ)⌋ : ℝ) := by
    have h0 := (hj i).1
    have hz : (((j i).toNat : ℕ) : ℤ) = j i := Int.toNat_of_nonneg h0
    have hr : (((j i).toNat : ℕ) : ℝ) = ((j i : ℤ) : ℝ) := by exact_mod_cast hz
    change (((j i).toNat : ℕ) : ℝ) - (4 * d : ℕ) = _
    rw [hr]
    dsimp only [j]
    push_cast
    ring
  have hcoord (i : Fin d) : |x i - gridPoint xW H k i| ≤ 3 / 4 * H / (4 * d : ℕ) := by
    have hx' : x i - xW i = 3 / 4 * H * t i := by
      dsimp only [t]
      field_simp
    have e : x i - gridPoint xW H k i =
        3 / 4 * H / (4 * d : ℕ) *
          (t i * (4 * d : ℕ) - (⌊t i * (4 * d : ℕ)⌋ : ℝ)) := by
      unfold gridPoint
      rw [hk i, show x i - (xW i + 3 / 4 * H * ((⌊t i * (4 * d : ℕ)⌋ : ℝ) / (4 * d : ℕ))) =
        (x i - xW i) - 3 / 4 * H * ((⌊t i * (4 * d : ℕ)⌋ : ℝ) / (4 * d : ℕ)) by ring, hx']
      field_simp
    have h0 : 0 ≤ t i * (4 * d : ℕ) - (⌊t i * (4 * d : ℕ)⌋ : ℝ) :=
      sub_nonneg.mpr (Int.floor_le _)
    have h1 : t i * (4 * d : ℕ) - (⌊t i * (4 * d : ℕ)⌋ : ℝ) ≤ 1 := by
      have := Int.lt_floor_add_one (t i * (4 * d : ℕ))
      linarith only [this]
    have hc : (0 : ℝ) ≤ 3 / 4 * H / (4 * d : ℕ) := by positivity
    rw [e, abs_of_nonneg (mul_nonneg hc h0)]
    exact mul_le_of_le_one_right hc h1
  change vecEuclideanNorm (x - gridPoint xW H k) ≤ H / 5
  have hsq : vecNormSq (x - gridPoint xW H k) ≤
      (d : ℝ) * (3 / 4 * H / (4 * d : ℕ)) ^ 2 := by
    have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (x - gridPoint xW H k) i * (x - gridPoint xW H k) i ≤
          (3 / 4 * H / (4 * d : ℕ)) ^ 2 := fun i _ => by
      rw [← pow_two, Pi.sub_apply, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    have hs := Finset.sum_le_sum h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (d : ℝ) * (3 / 4 * H / (4 * d : ℕ)) ^ 2 ≤ (H / 5) ^ 2 := by
    have e : (d : ℝ) * (3 / 4 * H / (4 * d : ℕ)) ^ 2 = 9 / 256 * H ^ 2 / d := by
      push_cast
      field_simp
      ring
    rw [e, div_le_iff₀ (by linarith only [hd1])]
    have h1 := le_mul_of_one_le_right (show 0 ≤ (H / 5) ^ 2 by positivity) hd1
    nlinarith only [h1, sq_nonneg H, hd1]
  unfold vecEuclideanNorm
  refine (Real.sqrt_le_sqrt (hsq.trans hb)).trans_eq ?_
  exact Real.sqrt_sq (by positivity)

end IsotropicDrift.UpdateCells

end
