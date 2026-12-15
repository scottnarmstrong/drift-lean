/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Positivity

/-! # The lattice-cone count (Section 14)

"If the walk from a start cell `a` to a target visits a cell `u` at distance `l r` from `a`, the
target lies in a cone of aperture `C/l` and length at most `4√d R`; so `u` is visited for a
fraction at most `ω_a(u) := C (1 + l)^{1-d}` of the targets."

Cells are the lattice points of `Fin d → ℤ` (the cell `u` is the closed unit cube about `u`).
`SegMeetsCell a y u` says that the closed cell `u` meets the segment from the centre `a` to the
centre `y`. Whatever the tie convention of the walk from `a` to `y` is, every cell it visits meets
the segment, so the count below bounds the number of targets whose walk visits `u`.

`card_filter_segMeetsCell_le`: among targets `y` within sup-distance `L` of `a`, at most
`6^d L^d / (1 + l)^{d-1}` have a segment meeting the cell `u` at sup-distance `l` from `a`.

Proof: with `v = y - a`, `w = u - a` and `|w_{k₀}| = l = max |w_k|`, a point of the segment gives
`t v_k - w_k = e_k`, `|e_k| ≤ 1/2`, so `|v_k w_{k₀} - v_{k₀} w_k| ≤ L`; given `v_{k₀}` each other
coordinate has at most `2L/l + 1` values.
-/

public section

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The closed unit cell about the lattice point `u` meets the segment from `a` to `y`. -/
@[expose] def SegMeetsCell (a y u : Fin d → ℤ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ k, |(a k : ℝ) + t * ((y k : ℝ) - a k) - u k| ≤ 1 / 2

/-- The sup-distance of lattice points, in cells. -/
@[expose] def latticeDist (a u : Fin d → ℤ) : ℕ := Finset.univ.sup fun k => (u k - a k).natAbs

theorem natAbs_sub_le_latticeDist (a u : Fin d → ℤ) (k : Fin d) :
    (u k - a k).natAbs ≤ latticeDist a u :=
  Finset.le_sup (f := fun k => (u k - a k).natAbs) (Finset.mem_univ k)

theorem exists_natAbs_eq_latticeDist (hd : 1 ≤ d) (a u : Fin d → ℤ) :
    ∃ k, (u k - a k).natAbs = latticeDist a u := by
  have : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ this fun k => (u k - a k).natAbs
  exact ⟨k, hk.symm⟩

/-- A finite set of integers with pairwise distances at most `D` has at most `D + 1` elements. -/
theorem card_le_of_pairwise_dist_le (S : Finset ℤ) (D : ℕ) (h : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ D) :
    S.card ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hm := S.min'_mem hS
    have hmin : ∀ x ∈ S, S.min' hS ≤ x := fun x hx => S.min'_le x hx
    set m := S.min' hS
    have hsub : S ⊆ Finset.Icc m (m + D) := by
      intro x hx
      have h1 := hmin x hx
      have h2 := h x hx m hm
      rw [Finset.mem_Icc]
      constructor
      · simpa using h1
      · have := abs_le.mp h2
        linarith
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega

/-- The integers `z ∈ [-L, L]` with `|z c - e| ≤ L` number at most `2L/|c| + 1`. -/
theorem card_filter_abs_mul_sub_le {c : ℤ} (hc : c ≠ 0) (e : ℤ) (L : ℕ) :
    ((Finset.Icc (-(L : ℤ)) L).filter fun z => |z * c - e| ≤ L).card ≤ 2 * L / c.natAbs + 1 := by
  apply card_le_of_pairwise_dist_le
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  have h1 : |(x - y) * c| ≤ 2 * L := by
    have e1 : (x - y) * c = (x * c - e) - (y * c - e) := by ring
    rw [e1]
    have := abs_sub (x * c - e) (y * c - e)
    have := hx.2
    have := hy.2
    linarith
  have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have h2 : (x - y).natAbs * c.natAbs ≤ 2 * L := by
    have : ((x - y).natAbs * c.natAbs : ℤ) ≤ ((2 * L : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, ← abs_mul]
      push_cast
      exact h1
    exact_mod_cast this
  have h3 : (x - y).natAbs ≤ 2 * L / c.natAbs := (Nat.le_div_iff_mul_le hpos).mpr h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

/-- Necessary condition for a segment from `a` towards `y` to meet the cell `u`. -/
theorem abs_cross_le_of_segMeetsCell {a y u : Fin d → ℤ} {L : ℕ} (hy : ∀ k, |y k - a k| ≤ L)
    (h : SegMeetsCell a y u) (k k₀ : Fin d) :
    |(y k - a k) * (u k₀ - a k₀) - (y k₀ - a k₀) * (u k - a k)| ≤ L := by
  obtain ⟨t, ht0, ht1, ht⟩ := h
  set e : Fin d → ℝ := fun j => (a j : ℝ) + t * ((y j : ℝ) - a j) - u j with he
  have hk := ht k
  have hk₀ := ht k₀
  have hyk : |((y k : ℝ) - a k)| ≤ L := by exact_mod_cast hy k
  have hyk₀ : |((y k₀ : ℝ) - a k₀)| ≤ L := by exact_mod_cast hy k₀
  have key : ((y k : ℝ) - a k) * ((u k₀ : ℝ) - a k₀) - ((y k₀ : ℝ) - a k₀) * ((u k : ℝ) - a k)
      = ((y k₀ : ℝ) - a k₀) * e k - ((y k : ℝ) - a k) * e k₀ := by
    simp only [he]; ring
  have : |((y k : ℝ) - a k) * ((u k₀ : ℝ) - a k₀) - ((y k₀ : ℝ) - a k₀) * ((u k : ℝ) - a k)|
      ≤ L := by
    rw [key]
    calc |((y k₀ : ℝ) - a k₀) * e k - ((y k : ℝ) - a k) * e k₀|
        ≤ |((y k₀ : ℝ) - a k₀) * e k| + |((y k : ℝ) - a k) * e k₀| := abs_sub _ _
      _ = |((y k₀ : ℝ) - a k₀)| * |e k| + |((y k : ℝ) - a k)| * |e k₀| := by
          rw [abs_mul, abs_mul]
      _ ≤ L * (1 / 2) + L * (1 / 2) := by
          gcongr
      _ = L := by ring
  exact_mod_cast this

/-- A cell meeting a segment from `a` of length at most `L` is within sup-distance `L` of `a`. -/
theorem latticeDist_le_of_segMeetsCell (hd : 1 ≤ d) {a y u : Fin d → ℤ} {L : ℕ}
    (hy : ∀ k, |y k - a k| ≤ L) (h : SegMeetsCell a y u) : latticeDist a u ≤ L := by
  obtain ⟨k₀, hk₀⟩ := exists_natAbs_eq_latticeDist hd a u
  obtain ⟨t, ht0, ht1, ht⟩ := h
  have h1 := ht k₀
  have h2 : |((y k₀ : ℝ) - a k₀)| ≤ L := by exact_mod_cast hy k₀
  have h3 : |((u k₀ : ℝ) - a k₀)| ≤ |t * ((y k₀ : ℝ) - a k₀)| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub ((u k₀ : ℝ) - a k₀) (t * ((y k₀ : ℝ) - a k₀))
    have e : (u k₀ : ℝ) - a k₀ - t * ((y k₀ : ℝ) - a k₀) =
        -((a k₀ : ℝ) + t * ((y k₀ : ℝ) - a k₀) - u k₀) := by ring
    rw [e, abs_neg] at this
    linarith
  have h4 : |t * ((y k₀ : ℝ) - a k₀)| ≤ L := by
    rw [abs_mul, abs_of_nonneg ht0]
    calc t * |((y k₀ : ℝ) - a k₀)| ≤ 1 * L := by gcongr
      _ = L := one_mul _
  have h5 : (latticeDist a u : ℝ) ≤ L + 1 / 2 := by
    rw [← hk₀]
    have : ((u k₀ - a k₀).natAbs : ℝ) = |((u k₀ : ℝ) - a k₀)| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [this]; linarith
  have h6 : (latticeDist a u : ℝ) < L + 1 := by linarith
  have : latticeDist a u < L + 1 := by exact_mod_cast h6
  omega

/-- Arithmetic of the count: `(2L+1) (2L/l + 1)^{d-1} ≤ 6^d L^d / (1 + l)^{d-1}` for `1 ≤ l ≤ L`. -/
theorem count_arith (hd : 1 ≤ d) {L l : ℕ} (hl : 1 ≤ l) (hlL : l ≤ L) :
    (((2 * L + 1) * (2 * L / l + 1) ^ (d - 1) : ℕ) : ℝ) ≤
      6 ^ d * (L : ℝ) ^ d / (1 + (l : ℝ)) ^ (d - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hl.trans hlL
  have hlL' : (l : ℝ) ≤ L := by exact_mod_cast hlL
  have hq : (1 : ℝ) ≤ L / l := (one_le_div hl0).mpr hlL'
  have hn : (((2 * L / l : ℕ) : ℝ) + 1) ≤ 3 * L / l := by
    have h1 : ((2 * L / l : ℕ) : ℝ) ≤ 2 * L / l := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * L) (n := l)
      push_cast at this
      exact this
    calc ((2 * L / l : ℕ) : ℝ) + 1 ≤ 2 * L / l + L / l := by linarith
      _ = 3 * L / l := by ring
  have hmain : (((2 * L + 1) * (2 * L / l + 1) ^ e : ℕ) : ℝ) ≤
      3 ^ (e + 1) * (L : ℝ) ^ (e + 1) / (l : ℝ) ^ e := by
    push_cast
    calc ((2 * (L : ℝ) + 1)) * ((((2 * L / l : ℕ)) : ℝ) + 1) ^ e
        ≤ (3 * L) * (3 * L / l) ^ e := by
          gcongr
          linarith
      _ = 3 ^ (e + 1) * (L : ℝ) ^ (e + 1) / (l : ℝ) ^ e := by
          rw [div_pow, mul_pow, pow_succ, pow_succ]
          field_simp
  refine hmain.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (1 + (l : ℝ)) ^ e ≤ 2 ^ (e + 1) * (l : ℝ) ^ e := by
    calc (1 + (l : ℝ)) ^ e ≤ (2 * l) ^ e := by
          gcongr
          linarith
      _ = 2 ^ e * (l : ℝ) ^ e := mul_pow _ _ _
      _ ≤ 2 ^ (e + 1) * (l : ℝ) ^ e := by
          gcongr
          · norm_num
          · omega
  have h4 : (6 : ℝ) ^ (e + 1) = 3 ^ (e + 1) * 2 ^ (e + 1) := by rw [← mul_pow]; norm_num
  rw [h4]
  calc 3 ^ (e + 1) * (L : ℝ) ^ (e + 1) * (1 + (l : ℝ)) ^ e
      ≤ 3 ^ (e + 1) * (L : ℝ) ^ (e + 1) * (2 ^ (e + 1) * (l : ℝ) ^ e) := by gcongr
    _ = 3 ^ (e + 1) * 2 ^ (e + 1) * (L : ℝ) ^ (e + 1) * (l : ℝ) ^ e := by ring

/-- The case `l = 0` of the count: all `(2L+1)^d` targets. -/
theorem card_le_of_sup_dist_le (a : Fin d → ℤ) {L : ℕ} (Λ : Finset (Fin d → ℤ))
    (hΛ : ∀ y ∈ Λ, ∀ k, |y k - a k| ≤ L) : Λ.card ≤ (2 * L + 1) ^ d := by
  classical
  have hsub : Λ ⊆ Fintype.piFinset fun k => Finset.Icc (a k - L) (a k + L) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro k
    have := abs_le.mp (hΛ y hy k)
    rw [Finset.mem_Icc]
    constructor <;> linarith [this.1, this.2]
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have h : ∀ k : Fin d, (Finset.Icc (a k - L) (a k + L)).card = 2 * L + 1 := fun k => by
    rw [Int.card_Icc]; omega
  simp [h]

open Classical in
/-- **Lattice-cone count** (Section 14). Among the targets `y ∈ Λ` within sup-distance `L` of the start
cell `a`, at most `6^d L^d / (1 + l)^{d-1}` have a segment from `a` meeting the cell `u` at
sup-distance `l = latticeDist a u` from `a`; that is, a fraction `≤ C (1 + l)^{1-d}`
(`C = 6^d` times the ratio of `L^d` to the number of targets). -/
theorem card_filter_segMeetsCell_le (hd : 1 ≤ d) (a u : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L)
    (Λ : Finset (Fin d → ℤ)) (hΛ : ∀ y ∈ Λ, ∀ k, |y k - a k| ≤ L) :
    ((Λ.filter fun y => SegMeetsCell a y u).card : ℝ) ≤
      6 ^ d * (L : ℝ) ^ d / (1 + (latticeDist a u : ℝ)) ^ (d - 1) := by
  classical
  set S := Λ.filter fun y => SegMeetsCell a y u with hS
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  by_cases hl : latticeDist a u = 0
  · rw [hl]
    have h1 : S.card ≤ (2 * L + 1) ^ d :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_le_of_sup_dist_le a Λ hΛ)
    have h2 : ((S.card : ℕ) : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast h1
    refine h2.trans ?_
    push_cast
    simp only [add_zero, one_pow, div_one]
    calc ((2 : ℝ) * L + 1) ^ d ≤ (6 * L) ^ d := by
          gcongr
          have : (1 : ℝ) ≤ L := by exact_mod_cast hL
          linarith
      _ = 6 ^ d * (L : ℝ) ^ d := mul_pow _ _ _
  · have hl1 : 1 ≤ latticeDist a u := Nat.pos_of_ne_zero hl
    rcases S.eq_empty_or_nonempty with hSe | ⟨y₀, hy₀⟩
    · rw [hSe]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    have hy₀' := Finset.mem_filter.mp hy₀
    have hlL : latticeDist a u ≤ L := latticeDist_le_of_segMeetsCell hd (hΛ y₀ hy₀'.1) hy₀'.2
    obtain ⟨k₀, hk₀⟩ := exists_natAbs_eq_latticeDist hd a u
    set c : ℤ := u k₀ - a k₀ with hc
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hk₀
      exact hl (by simpa using hk₀.symm)
    set n := 2 * L / latticeDist a u + 1 with hn
    let T : ℤ → Fin d → Finset ℤ := fun m k => if k = k₀ then {a k₀ + m} else
      ((Finset.Icc (-(L : ℤ)) L).filter fun z => |z * c - m * (u k - a k)| ≤ L).image
        fun z => z + a k
    have hsub : S ⊆ (Finset.Icc (-(L : ℤ)) L).biUnion fun m => Fintype.piFinset (T m) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      rw [Finset.mem_biUnion]
      have hm : y k₀ - a k₀ ∈ Finset.Icc (-(L : ℤ)) L := by
        have := abs_le.mp (hΛ y hy'.1 k₀)
        exact Finset.mem_Icc.mpr ⟨this.1, this.2⟩
      refine ⟨y k₀ - a k₀, hm, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k = k₀
      · simp [T, hk]
      · simp only [T, hk, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        have hz := abs_le.mp (hΛ y hy'.1 k)
        refine ⟨y k - a k, ⟨⟨hz.1, hz.2⟩, ?_⟩, by ring⟩
        exact abs_cross_le_of_segMeetsCell (hΛ y hy'.1) hy'.2 k k₀
    have hcardfix : ∀ m : ℤ, (Fintype.piFinset (T m)).card ≤ n ^ (d - 1) := by
      intro m
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have h1 : (T m k₀).card = 1 := by simp [T]
      rw [h1, one_mul]
      calc ∏ k ∈ Finset.univ.erase k₀, (T m k).card
          ≤ n ^ (Finset.univ.erase k₀).card := by
            refine Finset.prod_le_pow_card _ _ _ (fun k hk => ?_)
            have hk' : k ≠ k₀ := Finset.ne_of_mem_erase hk
            simp only [T, hk', ite_false]
            refine Finset.card_image_le.trans ?_
            have := card_filter_abs_mul_sub_le hc0 (m * (u k - a k)) L
            rwa [hk₀] at this
        _ = n ^ (d - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp
    have hcard : S.card ≤ (2 * L + 1) * n ^ (d - 1) := by
      calc S.card ≤ ((Finset.Icc (-(L : ℤ)) L).biUnion fun m => Fintype.piFinset (T m)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ m ∈ Finset.Icc (-(L : ℤ)) L, (Fintype.piFinset (T m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc (-(L : ℤ)) L, n ^ (d - 1) :=
            Finset.sum_le_sum fun m _ => hcardfix m
        _ = (2 * L + 1) * n ^ (d - 1) := by
            rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
            congr 1
            omega
    have hcast : (S.card : ℝ) ≤ (((2 * L + 1) * n ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcast.trans (count_arith hd hl1 hlL)

end IsotropicDrift.Foundations
