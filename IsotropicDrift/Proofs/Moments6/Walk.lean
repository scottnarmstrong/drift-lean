/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.LatticeCone
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # The walk between two lattice cells (Section 14, Step 5)

"The *walk* from a point `p` to a cell `y` is the sequence of cells visited by the segment from
the center of the cell containing `p` to the center of `y`, the coordinate steps at a tied
crossing being taken in increasing order. Consecutive cells of a walk share a face, each
coordinate index changes monotonically, and the walk stays in the coordinate box of its end
cells."

Cells are the points of `Fin d → ℤ` (the cell `u` is the closed unit cube about `u`). The walk
from the cell `a` to the cell `y` is defined by its crossing counts: `walkCnt a y m k` is the
number of crossings of coordinate `k` after `m` steps. Coordinate `k` is *pending* while
`walkCnt < |y k - a k|`; its next crossing happens at the time `(2c+1)/(2|y k - a k|)` of the
segment `a + t (y - a)`, `0 ≤ t ≤ 1`, and the step goes to the pending coordinate with the
smallest crossing time, the smallest index at a tie (`nextCoord_spec`).

* `walkCell a y m`: the `m`-th cell, `walkCell a y 0 = a`, `walkCell a y m = y` for `m ≥ walkLen`;
* `walkCell_step`: consecutive cells differ in exactly one coordinate, by one;
* `walkCell_monotone_or_antitone`, `walkCell_mem_Icc`: monotone in every coordinate, inside the
  coordinate box of `a` and `y`;
* `segMeetsCell_walkCell`: every cell of the walk meets the segment from `a` to `y`.
-/

public section

open Finset IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- The number of cells the walk crosses in coordinate `k`. -/
@[expose] def wLen (a y : Fin d → ℤ) (k : Fin d) : ℕ := (y k - a k).natAbs

/-- The total number of steps of the walk from `a` to `y`. -/
@[expose] def walkLen (a y : Fin d → ℤ) : ℕ := ∑ k, wLen a y k

/-- The time at which coordinate `k` makes its next crossing, after `c k` crossings. -/
@[expose] def crossTime (a y : Fin d → ℤ) (c : Fin d → ℕ) (k : Fin d) : ℚ :=
  (2 * (c k : ℚ) + 1) / (2 * (wLen a y k : ℚ))

/-- The order of crossings: by time, then by coordinate index. -/
@[expose] def crossKey (a y : Fin d → ℤ) (c : Fin d → ℕ) (k : Fin d) : ℚ ×ₗ Fin d :=
  toLex (crossTime a y c k, k)

/-- The coordinates that still have to cross. -/
@[expose] def pendingSet (a y : Fin d → ℤ) (c : Fin d → ℕ) : Finset (Fin d) :=
  univ.filter fun k => c k < wLen a y k

/-- The coordinate that crosses next: the pending one with the least crossing time, and the
least index among ties. -/
@[expose] noncomputable def nextCoord (a y : Fin d → ℤ) (c : Fin d → ℕ)
    (h : (pendingSet a y c).Nonempty) : Fin d :=
  (exists_min_image _ (crossKey a y c) h).choose

theorem nextCoord_spec (a y : Fin d → ℤ) (c : Fin d → ℕ) (h : (pendingSet a y c).Nonempty) :
    nextCoord a y c h ∈ pendingSet a y c ∧
      ∀ k ∈ pendingSet a y c, crossKey a y c (nextCoord a y c h) ≤ crossKey a y c k :=
  (exists_min_image _ (crossKey a y c) h).choose_spec

/-- One step of the walk on crossing counts. -/
@[expose] noncomputable def stepCnt (a y : Fin d → ℤ) (c : Fin d → ℕ) : Fin d → ℕ :=
  if h : (pendingSet a y c).Nonempty then
    Function.update c (nextCoord a y c h) (c (nextCoord a y c h) + 1)
  else c

/-- The crossing counts after `m` steps. -/
@[expose] noncomputable def walkCnt (a y : Fin d → ℤ) : ℕ → Fin d → ℕ
  | 0 => 0
  | m + 1 => stepCnt a y (walkCnt a y m)

/-- The `m`-th cell of the walk from the cell `a` to the cell `y`. -/
@[expose] noncomputable def walkCell (a y : Fin d → ℤ) (m : ℕ) : Fin d → ℤ :=
  fun k => a k + Int.sign (y k - a k) * (walkCnt a y m k : ℤ)

section basic

variable (a y : Fin d → ℤ)

theorem walkCnt_zero : walkCnt a y 0 = 0 := rfl

theorem walkCell_zero : walkCell a y 0 = a := by
  funext k
  simp [walkCell, walkCnt_zero]

private theorem mem_pendingSet {c : Fin d → ℕ} {k : Fin d} :
    k ∈ pendingSet a y c ↔ c k < wLen a y k := by simp [pendingSet]

private theorem stepCnt_le {c : Fin d → ℕ} (hc : ∀ k, c k ≤ wLen a y k) (k : Fin d) :
    stepCnt a y c k ≤ wLen a y k := by
  unfold stepCnt
  split_ifs with h
  · have hp := (nextCoord_spec a y c h).1
    rw [mem_pendingSet] at hp
    by_cases hk : k = nextCoord a y c h
    · subst hk
      simpa using Nat.succ_le_of_lt hp
    · rw [Function.update_of_ne hk]
      exact hc k
  · exact hc k

theorem walkCnt_le (m : ℕ) (k : Fin d) : walkCnt a y m k ≤ wLen a y k := by
  induction m generalizing k with
  | zero => simp [walkCnt_zero]
  | succ m ih => exact stepCnt_le a y ih k

private theorem le_stepCnt (c : Fin d → ℕ) (k : Fin d) : c k ≤ stepCnt a y c k := by
  unfold stepCnt
  split_ifs with h
  · by_cases hk : k = nextCoord a y c h
    · subst hk
      simp
    · rw [Function.update_of_ne hk]
  · exact le_rfl

theorem walkCnt_mono (k : Fin d) : Monotone fun m => walkCnt a y m k :=
  monotone_nat_of_le_succ fun _ => le_stepCnt a y _ k

private theorem sum_stepCnt (c : Fin d → ℕ) :
    ∑ k, stepCnt a y c k = if (pendingSet a y c).Nonempty then ∑ k, c k + 1 else ∑ k, c k := by
  unfold stepCnt
  split_ifs with h
  · have hp := (nextCoord_spec a y c h).1
    rw [Finset.sum_update_of_mem (mem_univ _)]
    rw [← Finset.add_sum_erase _ _ (mem_univ (nextCoord a y c h))]
    simp only [Finset.sdiff_singleton_eq_erase]
    omega
  · rfl

private theorem pending_nonempty_iff {c : Fin d → ℕ} (hc : ∀ k, c k ≤ wLen a y k) :
    (pendingSet a y c).Nonempty ↔ ∑ k, c k < walkLen a y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_pendingSet] at hk
    exact Finset.sum_lt_sum (fun j _ => hc j) ⟨k, mem_univ _, hk⟩
  · intro h
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : ∀ k, c k = wLen a y k := by
      intro k
      have : k ∉ pendingSet a y c := by simp [hne]
      rw [mem_pendingSet] at this
      exact le_antisymm (hc k) (not_lt.mp this)
    simp only [walkLen, this] at h
    exact lt_irrefl _ h

/-- The walk makes one step per crossing: after `m` steps `min m N` crossings are done. -/
theorem sum_walkCnt (m : ℕ) : ∑ k, walkCnt a y m k = min m (walkLen a y) := by
  induction m with
  | zero => simp [walkCnt_zero]
  | succ m ih =>
    have hc := walkCnt_le a y m
    have := sum_stepCnt a y (walkCnt a y m)
    have hpend := pending_nonempty_iff a y hc
    change ∑ k, stepCnt a y (walkCnt a y m) k = _
    rw [this]
    by_cases h : (pendingSet a y (walkCnt a y m)).Nonempty
    · have := hpend.mp h
      rw [ite_eq_left h, ih]
      omega
    · have := (not_congr hpend).mp h
      rw [ite_eq_right h, ih]
      omega

theorem walkCnt_eq_of_ge {m : ℕ} (hm : walkLen a y ≤ m) (k : Fin d) :
    walkCnt a y m k = wLen a y k := by
  have hs := sum_walkCnt a y m
  rw [min_eq_right hm] at hs
  by_contra hne
  have hlt : walkCnt a y m k < wLen a y k := lt_of_le_of_ne (walkCnt_le a y m k) hne
  have := Finset.sum_lt_sum (fun j _ => walkCnt_le a y m j) ⟨k, mem_univ _, hlt⟩
  rw [hs] at this
  exact lt_irrefl _ this

theorem walkCell_end {m : ℕ} (hm : walkLen a y ≤ m) : walkCell a y m = y := by
  funext k
  simp only [walkCell, walkCnt_eq_of_ge a y hm k, wLen]
  have : ((y k - a k).natAbs : ℤ) = |y k - a k| := (Int.abs_eq_natAbs _).symm
  rw [this, Int.sign_mul_abs]
  simp

private theorem sign_cases (v : ℤ) :
    (Int.sign v = 1 ∧ 0 < v) ∨ (Int.sign v = 0 ∧ v = 0) ∨ (Int.sign v = -1 ∧ v < 0) := by
  rcases lt_trichotomy v 0 with h | h | h
  · exact Or.inr (Or.inr ⟨Int.sign_eq_neg_one_of_neg h, h⟩)
  · exact Or.inr (Or.inl ⟨by simp [h], h⟩)
  · exact Or.inl ⟨Int.sign_eq_one_of_pos h, h⟩

theorem walkCnt_step {m : ℕ} (hm : m < walkLen a y) :
    ∃ k, wLen a y k ≠ 0 ∧ walkCnt a y (m + 1) k = walkCnt a y m k + 1 ∧
      ∀ l, l ≠ k → walkCnt a y (m + 1) l = walkCnt a y m l := by
  have hc := walkCnt_le a y m
  have hpend : (pendingSet a y (walkCnt a y m)).Nonempty := by
    rw [pending_nonempty_iff a y hc, sum_walkCnt]
    omega
  refine ⟨nextCoord a y _ hpend, ?_, ?_, ?_⟩
  · have := (nextCoord_spec a y _ hpend).1
    rw [mem_pendingSet] at this
    omega
  · change stepCnt a y _ _ = _
    simp [stepCnt, hpend]
  · intro l hl
    change stepCnt a y _ _ = _
    simp [stepCnt, hpend, Function.update_of_ne hl]

theorem walkCell_step {m : ℕ} (hm : m < walkLen a y) :
    ∃ k, walkCell a y (m + 1) k ≠ walkCell a y m k ∧
      ∀ l, l ≠ k → walkCell a y (m + 1) l = walkCell a y m l := by
  obtain ⟨k, hk, h1, h2⟩ := walkCnt_step a y hm
  refine ⟨k, ?_, fun l hl => ?_⟩
  · have hne : y k - a k ≠ 0 := by
      intro h
      apply hk
      simp [wLen, h]
    have hs : Int.sign (y k - a k) ≠ 0 := by
      rcases sign_cases (y k - a k) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact one_ne_zero
      · exact absurd h hne
      · rw [h]; exact neg_ne_zero.mpr one_ne_zero
    simp only [walkCell, h1]
    intro h
    apply hs
    have : Int.sign (y k - a k) * ((walkCnt a y m k + 1 : ℕ) : ℤ) =
        Int.sign (y k - a k) * (walkCnt a y m k : ℤ) := by linarith only [h]
    have := this
    push_cast at this
    linarith only [this]
  · simp only [walkCell, h2 l hl]

theorem walkCell_monotone_or_antitone (n : ℕ) (k : Fin d) :
    MonotoneOn (fun j => walkCell a y j k) (Set.Iic n) ∨
      AntitoneOn (fun j => walkCell a y j k) (Set.Iic n) := by
  have hm : Monotone fun j => (walkCnt a y j k : ℤ) := fun i j h => by
    exact Int.ofNat_le.mpr (walkCnt_mono a y k h)
  rcases sign_cases (y k - a k) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · left
    intro i _ j _ hij
    simp only [walkCell, h]
    simpa using hm hij
  · left
    intro i _ j _ _
    simp [walkCell, h]
  · right
    intro i _ j _ hij
    have := hm hij
    simp only [walkCell, h]
    linarith only [this]

theorem walkCell_mem_Icc (m : ℕ) (k : Fin d) :
    min (a k) (y k) ≤ walkCell a y m k ∧ walkCell a y m k ≤ max (a k) (y k) := by
  have hc : (walkCnt a y m k : ℤ) ≤ |y k - a k| := by
    have := walkCnt_le a y m k
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have h0 : (0 : ℤ) ≤ walkCnt a y m k := by positivity
  simp only [walkCell]
  rcases sign_cases (y k - a k) with ⟨h, hp⟩ | ⟨h, hz⟩ | ⟨h, hn⟩
  · rw [abs_of_pos hp] at hc
    rw [h]
    constructor
    · exact (min_le_left _ _).trans (by linarith only [h0])
    · exact le_max_of_le_right (by linarith only [hc])
  · rw [h]
    simp
  · rw [abs_of_neg hn] at hc
    rw [h]
    constructor
    · exact min_le_of_right_le (by linarith only [hc])
    · exact (by linarith only [h0] : a k + -1 * (walkCnt a y m k : ℤ) ≤ a k).trans (le_max_left _ _)

/-- The invariant behind `segMeetsCell_walkCell`: a time `t ∈ [0,1]` with every coordinate
within half a cell of the segment point. -/
private def SegInv (c : Fin d → ℕ) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ k, 2 * (c k : ℚ) - 1 ≤ 2 * t * wLen a y k) ∧
    ∀ k, c k < wLen a y k → 2 * t * wLen a y k ≤ 2 * (c k : ℚ) + 1

private theorem stepCnt_apply {c : Fin d → ℕ} (h : (pendingSet a y c).Nonempty) {k₀ : Fin d}
    (hk₀ : k₀ = nextCoord a y c h) (k : Fin d) :
    stepCnt a y c k = if k = k₀ then c k + 1 else c k := by
  subst hk₀
  unfold stepCnt
  rw [dite_eq_left h, Function.update_apply]
  by_cases hk : k = nextCoord a y c h
  · subst hk; simp
  · simp [hk]

private theorem segInv_step {c : Fin d → ℕ}
    (hinv : SegInv a y c) : SegInv a y (stepCnt a y c) := by
  obtain ⟨t, ht0, ht1, ha, hb⟩ := hinv
  by_cases h : (pendingSet a y c).Nonempty
  · obtain ⟨hmem, hmin⟩ := nextCoord_spec a y c h
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = nextCoord a y c h := ⟨_, rfl⟩
    rw [← hk₀] at hmem hmin
    have happ := stepCnt_apply a y h hk₀
    rw [mem_pendingSet] at hmem
    have hpos : (0 : ℚ) < wLen a y k₀ := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hmem)
    have hcast : (c k₀ : ℚ) + 1 ≤ wLen a y k₀ := by exact_mod_cast hmem
    obtain ⟨s, hs⟩ : ∃ s : ℚ, s = crossTime a y c k₀ := ⟨_, rfl⟩
    have hsv : 2 * s * wLen a y k₀ = 2 * (c k₀ : ℚ) + 1 := by
      have hne : (wLen a y k₀ : ℚ) ≠ 0 := hpos.ne'
      rw [hs, crossTime]
      field_simp
    have hts : t ≤ s := by
      have := hb k₀ hmem
      rw [← hsv] at this
      have h2 : 2 * t * wLen a y k₀ ≤ 2 * s * wLen a y k₀ := this
      have := le_of_mul_le_mul_right h2 hpos
      linarith only [this]
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · rw [hs, crossTime]; positivity
    · have : 2 * s * wLen a y k₀ ≤ 2 * wLen a y k₀ := by linarith only [hsv, hcast]
      have h3 : s * wLen a y k₀ ≤ 1 * wLen a y k₀ := by linarith only [this]
      exact le_of_mul_le_mul_right h3 hpos
    · intro k
      rw [happ]
      by_cases hk : k = k₀
      · subst hk
        simp only [ite_true]
        push_cast
        linarith only [hsv]
      · simp only [hk, ite_false]
        have := ha k
        have h3 : 2 * t * wLen a y k ≤ 2 * s * wLen a y k := by
          have : (0 : ℚ) ≤ wLen a y k := by positivity
          nlinarith only [hts, this]
        linarith only [this, h3]
    · intro k hk
      rw [happ] at hk ⊢
      by_cases hkk : k = k₀
      · subst hkk
        simp only [ite_true]
        push_cast
        linarith only [hsv]
      · simp only [hkk, ite_false] at hk ⊢
        have hkp : k ∈ pendingSet a y c := by rw [mem_pendingSet]; exact hk
        have hle := hmin k hkp
        have hfst : s ≤ crossTime a y c k := by
          rw [crossKey, crossKey, Prod.Lex.toLex_le_toLex] at hle
          rw [hs]
          rcases hle with hlt | ⟨heq, -⟩
          · exact hlt.le
          · exact heq.le
        have hposk : (0 : ℚ) < wLen a y k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
        have hv : 2 * crossTime a y c k * wLen a y k = 2 * (c k : ℚ) + 1 := by
          rw [crossTime]
          have hne : (wLen a y k : ℚ) ≠ 0 := hposk.ne'
          field_simp
        have : 2 * s * wLen a y k ≤ 2 * crossTime a y c k * wLen a y k :=
          mul_le_mul_of_nonneg_right (by linarith only [hfst]) hposk.le
        linarith only [this, hv]
  · have : stepCnt a y c = c := by simp [stepCnt, h]
    rw [this]
    exact ⟨t, ht0, ht1, ha, hb⟩

private theorem segInv_walkCnt (m : ℕ) : SegInv a y (walkCnt a y m) := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, zero_le_one, fun k => ?_, fun k hk => ?_⟩
    · simp only [walkCnt_zero, Pi.zero_apply, Nat.cast_zero]
      have : (0 : ℚ) ≤ wLen a y k := by positivity
      linarith only [this]
    · simp [walkCnt_zero]
  | succ m ih => exact segInv_step a y ih

/-- Every cell of the walk from `a` to `y` meets the segment from the center of `a` to the
center of `y`. -/
theorem segMeetsCell_walkCell (m : ℕ) : SegMeetsCell a y (walkCell a y m) := by
  obtain ⟨t, ht0, ht1, ha, hb⟩ := segInv_walkCnt a y m
  refine ⟨t, by exact_mod_cast ht0, by exact_mod_cast ht1, fun k => ?_⟩
  have hle := walkCnt_le a y m k
  have hlow : (walkCnt a y m k : ℝ) - 1 / 2 ≤ t * wLen a y k := by
    have := ha k
    have : (2 * (walkCnt a y m k : ℝ) - 1) ≤ 2 * t * wLen a y k := by exact_mod_cast this
    linarith only [this]
  have hup : (t : ℝ) * wLen a y k ≤ walkCnt a y m k + 1 / 2 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hb k hlt
      have : 2 * (t : ℝ) * wLen a y k ≤ 2 * (walkCnt a y m k : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    · have h1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
      have h2 : (0 : ℝ) ≤ wLen a y k := by positivity
      have : (t : ℝ) * wLen a y k ≤ 1 * wLen a y k := mul_le_mul_of_nonneg_right h1 h2
      have h3 : (walkCnt a y m k : ℝ) = wLen a y k := by exact_mod_cast heq
      linarith only [this, h3]
  have hkey : (a k : ℝ) + t * ((y k : ℝ) - a k) - (walkCell a y m k : ℤ) =
      Int.sign (y k - a k) * (t * wLen a y k - walkCnt a y m k) := by
    simp only [walkCell, wLen]
    push_cast
    have hsa : ((y k : ℝ) - a k) = (Int.sign (y k - a k) : ℝ) * |((y k : ℝ) - a k)| := by
      have := congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_abs (y k - a k)).symm
      push_cast at this
      exact this
    have hnat : (((y k - a k).natAbs : ℕ) : ℝ) = |(y k : ℝ) - a k| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [hnat]
    linear_combination (t : ℝ) * hsa
  rw [hkey, abs_mul]
  have hs : |(Int.sign (y k - a k) : ℝ)| ≤ 1 := by
    rcases sign_cases (y k - a k) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have habs : |(t : ℝ) * wLen a y k - walkCnt a y m k| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [hlow, hup]
  calc _ ≤ 1 * (1 / 2) := mul_le_mul hs habs (abs_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

end basic

end IsotropicDrift.Proofs.Moments6

end
