/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Tree
public import IsotropicDrift.Proofs.Moments9.Region
import Mathlib.Tactic.Linarith

/-!
# Legs of the tree as legs of a comparison record (Section 14)

A record lists a leg "by its first cell, … and its successive steps in `{-1,0,1}^d ∖ {0}`".

* `mom9Encode`: a leg of the tree (a list of cells in which consecutive cells are distinct
  neighbours) as a leg of a record, with the same cells (`mom9_legCells_encode`) and length
  (`mom9_legLength_encode`);
* `mom9Tree`: the list of the legs of all levels of a record, from a family of legs `f i U a` and
  sets `S i` of cells with "the cells of the legs of `S (h+1)` are `S h`"; it determines the sets
  `S i` (`mom9_treeCells`) and the legs `f` (`mom9_treeLeg`).
-/

public section

open Finset IsotropicDrift.Moments7
open IsotropicDrift.Proofs.Moments6

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- Consecutive cells of the leg are distinct neighbours. -/
@[expose] def Mom9Steps (l : Leg d) : Prop :=
  ∀ m, m + 1 < l.len → l.cell (m + 1) ≠ l.cell m ∧ Mom9Near (l.cell m) (l.cell (m + 1))

/-- The step from the cell `x` to the distinct neighbouring cell `y`. -/
@[expose] def mom9Step (x y : Fin d → ℤ) (h : y ≠ x ∧ Mom9Near x y) : Mom7Step d :=
  ⟨fun k => ⟨(y k - x k + 1).toNat, by
    have := abs_le.mp (h.2 k)
    omega⟩, by
    intro he
    apply h.1
    funext k
    have h1 := congrArg Fin.val (congrFun he k)
    have := abs_le.mp (h.2 k)
    simp only [Fin.val_one] at h1
    omega⟩

theorem mom9_stepVec (x y : Fin d → ℤ) (h : y ≠ x ∧ Mom9Near x y) :
    x + mom7StepVec (mom9Step x y h) = y := by
  funext k
  have := abs_le.mp (h.2 k)
  change x k + (((y k - x k + 1).toNat : ℤ) - 1) = y k
  omega

open Classical in
/-- A leg of the tree as a leg of a record. -/
@[expose] noncomputable def mom9Encode (l : Leg d) : Mom7Leg d :=
  if h : Mom9Steps l ∧ l.len ≠ 0 then
    some (l.cell 0, List.ofFn fun m : Fin (l.len - 1) =>
      mom9Step (l.cell m) (l.cell (m + 1)) (h.1 m (by omega)))
  else none

private theorem mom9_scanl_ofFn {X S : Type*} (f : X → S → X) :
    ∀ (n : ℕ) (c : ℕ → X) (s : Fin n → S), (∀ m : Fin n, f (c m) (s m) = c (m + 1)) →
      (List.ofFn s).scanl f (c 0) = (List.range (n + 1)).map c := by
  intro n
  induction n with
  | zero => intro c s _; simp
  | succ n ih =>
    intro c s h
    rw [List.ofFn_succ, List.scanl_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    have h0 : f (c 0) (s 0) = c 1 := h 0
    rw [h0]
    exact ih (fun m => c (m + 1)) (fun m => s m.succ) fun m => h m.succ

/-- The encoded leg has the same cells. -/
theorem mom9_legCells_encode {l : Leg d} (h : Mom9Steps l) :
    mom7LegCells (mom9Encode l) = (List.range l.len).map l.cell := by
  unfold mom9Encode
  by_cases h0 : l.len = 0
  · rw [dite_eq_right (fun h' => h'.2 h0), h0]
    rfl
  rw [dite_eq_left ⟨h, h0⟩]
  have e : l.len - 1 + 1 = l.len := by omega
  conv_rhs => rw [← e]
  exact mom9_scanl_ofFn _ (l.len - 1) l.cell _ fun m => mom9_stepVec _ _ _

/-- The encoded leg has the same length. -/
theorem mom9_legLength_encode {l : Leg d} (h : Mom9Steps l) :
    mom7LegLength (mom9Encode l) = l.len := by
  rw [← mom7_length_legCells, mom9_legCells_encode h, List.length_map, List.length_range]

/-- The encoded leg is empty exactly when the leg is. -/
theorem mom9_encode_ne_none {l : Leg d} (h : mom9Encode l ≠ none) : l.len ≠ 0 := by
  intro h0
  apply h
  unfold mom9Encode
  exact dite_eq_right fun h' => h'.2 h0

/-- Validity of the encoded leg: first cell in `2.6U`, all cells in `2.5U`. -/
theorem mom9_valid_encode {l : Leg d} (h : Mom9Steps l) (U : LCube d)
    (hc : ∀ m < l.len, CellIn (5 / 2) U (l.cell m)) :
    Mom7LegValid U.c U.n (mom9Encode l) := by
  have hmem : ∀ y ∈ mom7LegCells (mom9Encode l), ∀ k, 4 * |y k - U.c k| + 2 ≤ 5 * (U.n : ℤ) := by
    intro y hy k
    rw [mom9_legCells_encode h, List.mem_map] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have h1 := hc m (List.mem_range.mp hm) k
    have h2 : 4 * |(l.cell m k : ℝ) - U.c k| + 2 ≤ 5 * (U.n : ℝ) := by linarith only [h1]
    exact_mod_cast h2
  refine ⟨fun p hp k => ?_, hmem⟩
  have hp1 : p.1 ∈ mom7LegCells (mom9Encode l) := by
    rw [Option.mem_def] at hp
    rw [hp]
    change p.1 ∈ p.2.scanl _ p.1
    cases p.2 <;> simp
  have h := hmem p.1 hp1 k
  have h0 := abs_nonneg (p.1 k - U.c k)
  omega

/-- The legs of all levels of a record, from the legs `f` and the sets `S`. -/
@[expose] def mom9Tree (L : ℕ → ℕ) (S : ℕ → Finset (Fin d → ℤ))
    (f : ℕ → (Fin d → ℤ) → Fin 2 → Mom7Leg d) :
    (k : ℕ) → (Q : Finset (Fin d → ℤ)) → Q = S k →
      (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ S i, ∀ a,
        Mom7LegValid (fun j => (L (i - 1) : ℤ) * U j) (L (i - 1)) (f i U a)) →
      (∀ h < k, mom7Kids (S (h + 1)) (fun U a => f (h + 1) U.1 a) = S h) →
      Mom7Tree L k Q
  | 0, _, _, _, _ => PUnit.unit
  | k + 1, Q, hQ, hv, hk =>
    ⟨fun U a => ⟨f (k + 1) U.1 a,
        hv (k + 1) (Nat.le_add_left 1 k) le_rfl U.1 (hQ ▸ U.2) a⟩,
      mom9Tree L S f k _ (by subst hQ; exact hk k (Nat.lt_succ_self k))
        (fun i h1 h2 => hv i h1 (h2.trans (Nat.le_succ k)))
        (fun h hh => hk h (hh.trans (Nat.lt_succ_self k)))⟩

/-- The sets of the list are the sets `S i`. -/
theorem mom9_treeCells (L : ℕ → ℕ) (S : ℕ → Finset (Fin d → ℤ))
    (f : ℕ → (Fin d → ℤ) → Fin 2 → Mom7Leg d) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (hQ : Q = S k) (hv) (hk), ∀ i ≤ k,
      mom7TreeCells L k Q (mom9Tree L S f k Q hQ hv hk) i = S i := by
  intro k
  induction k with
  | zero =>
    intro Q hQ hv hk i hi
    obtain rfl : i = 0 := by omega
    exact hQ
  | succ k ih =>
    intro Q hQ hv hk i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have e : mom7TreeCells L (k + 1) Q (mom9Tree L S f (k + 1) Q hQ hv hk) i =
          mom7TreeCells L k _ (mom9Tree L S f (k + 1) Q hQ hv hk).2 i := ite_eq_right h.ne
      rw [e]
      exact ih _ _ _ _ i (by omega)
    · obtain rfl : i = k + 1 := by omega
      exact (mom7_treeCells_top L (k + 1) Q _).trans hQ

/-- The legs of the list are the legs `f`. -/
theorem mom9_treeLeg (L : ℕ → ℕ) (S : ℕ → Finset (Fin d → ℤ))
    (f : ℕ → (Fin d → ℤ) → Fin 2 → Mom7Leg d) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (hQ : Q = S k) (hv) (hk), ∀ i, 1 ≤ i → i ≤ k →
      ∀ U ∈ S i, ∀ a, mom7TreeLeg L k Q (mom9Tree L S f k Q hQ hv hk) i U a = f i U a := by
  intro k
  induction k with
  | zero => intro Q hQ hv hk i h1 h2; omega
  | succ k ih =>
    intro Q hQ hv hk i h1 h2 U hU a
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have e : mom7TreeLeg L (k + 1) Q (mom9Tree L S f (k + 1) Q hQ hv hk) i U a =
          mom7TreeLeg L k _ (mom9Tree L S f (k + 1) Q hQ hv hk).2 i U a := ite_eq_right h.ne
      rw [e]
      exact ih _ _ _ _ i h1 (by omega) U hU a
    · obtain rfl : i = k + 1 := by omega
      have hUQ : U ∈ Q := hQ ▸ hU
      change (if k + 1 = k + 1 then
        (if h : U ∈ Q then ((mom9Tree L S f (k + 1) Q hQ hv hk).1 ⟨U, h⟩ a).1 else none)
        else _) = f (k + 1) U a
      rw [ite_eq_left rfl, dite_eq_left hUQ]
      rfl

end IsotropicDrift.Proofs.Moments9

end
