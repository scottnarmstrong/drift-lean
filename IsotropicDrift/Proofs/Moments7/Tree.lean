/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Legs
import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

/-!
# The legs of all levels of a comparison record (Section 14)

`Mom7Tree L k Q` lists, for the cubes of level `k` in `Q` and then level by level downwards, the two
legs of every cube. The cubes of level `i ≥ 1` below the top are cells; the cell with index `U`
has, in the grid of level `i - 1`, centre `L_{i-1} U` and ratio `L_{i-1}`. The legs determine the
children, hence all the sets `𝒬_i`. The weights of all such lists sum to at most one.
-/

public section

open Finset
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {d : ℕ}

/-- The children: all cells of the two legs of the cubes of `Q`. -/
@[expose] def mom7Kids (Q : Finset (Fin d → ℤ)) (legs : Q → Fin 2 → Mom7Leg d) :
    Finset (Fin d → ℤ) :=
  Q.attach.biUnion fun U => univ.biUnion fun a => (mom7LegCells (legs U a)).toFinset

/-- The legs of the cubes of level `k` in `Q` and of all their descendants. -/
@[expose] def Mom7Tree (L : ℕ → ℕ) : ℕ → Finset (Fin d → ℤ) → Type
  | 0, _ => PUnit
  | k + 1, Q =>
    Σ f : (∀ U : Q, Fin 2 → Mom7ValidLeg (fun j => (L k : ℤ) * U.1 j) (L k)),
      Mom7Tree L k (mom7Kids Q fun U a => (f U a).1)

/-- There are countably many such lists. -/
theorem mom7_tree_countable (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)), Countable (Mom7Tree L k Q)
  | 0, _ => inferInstanceAs (Countable PUnit)
  | k + 1, Q => by
    have (Q' : Finset (Fin d → ℤ)) : Countable (Mom7Tree L k Q') := mom7_tree_countable L k Q'
    exact inferInstanceAs (Countable (Σ f : (∀ U : Q,
      Fin 2 → Mom7ValidLeg (fun j => (L k : ℤ) * U.1 j) (L k)),
      Mom7Tree L k (mom7Kids Q fun U a => (f U a).1)))

instance (L : ℕ → ℕ) (k : ℕ) (Q : Finset (Fin d → ℤ)) : Countable (Mom7Tree L k Q) :=
  mom7_tree_countable L k Q

/-- The product of the weights of all legs. -/
@[expose] noncomputable def mom7TreeWeight (L : ℕ → ℕ) :
    (k : ℕ) → (Q : Finset (Fin d → ℤ)) → Mom7Tree L k Q → ℝ
  | 0, _, _ => 1
  | k + 1, _, t => (∏ U, ∏ a, mom7LegWeight (L k) (t.1 U a).1) * mom7TreeWeight L k _ t.2

/-- The cubes of level `i` determined by the list. -/
@[expose] def mom7TreeCells (L : ℕ → ℕ) :
    (k : ℕ) → (Q : Finset (Fin d → ℤ)) → Mom7Tree L k Q → ℕ → Finset (Fin d → ℤ)
  | 0, Q, _, i => if i = 0 then Q else ∅
  | k + 1, Q, t, i => if i = k + 1 then Q else mom7TreeCells L k _ t.2 i

/-- The leg `a` of the cube `U` of level `i`. -/
@[expose] def mom7TreeLeg (L : ℕ → ℕ) :
    (k : ℕ) → (Q : Finset (Fin d → ℤ)) → Mom7Tree L k Q → ℕ → (Fin d → ℤ) → Fin 2 → Mom7Leg d
  | 0, _, _, _, _, _ => none
  | k + 1, Q, t, i, U, a =>
    if i = k + 1 then (if h : U ∈ Q then (t.1 ⟨U, h⟩ a).1 else none)
    else mom7TreeLeg L k _ t.2 i U a

/-- A sum over a finite product of a product is at most the product of the sums. -/
private theorem mom7_tsum_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (g : ∀ i, β i → ℝ≥0∞) :
    ∑' f : ∀ i, β i, ∏ i, g i (f i) ≤ ∏ i, ∑' b, g i b := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hs : s ⊆ Fintype.piFinset fun i => s.image fun f => f i := fun f hf =>
    Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hf
  refine (sum_le_sum_of_subset hs).trans ?_
  rw [← prod_univ_sum (fun i => s.image fun f => f i) g]
  exact prod_le_prod fun i _ => ENNReal.sum_le_tsum _

/-- Tree weights are positive. -/
theorem mom7_treeWeight_pos (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q), (∀ j < k, 1 ≤ L j) →
      0 < mom7TreeWeight L k Q t
  | 0, _, _, _ => one_pos
  | k + 1, _, t, h =>
    mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => mom7_legWeight_pos (h k k.lt_succ_self) _)
      (mom7_treeWeight_pos L k _ t.2 fun j hj => h j (hj.trans k.lt_succ_self))

/-- **The weights of the leg lists sum to at most one**, summing first over the legs of the last
level, then the level above, and so on (Section 14). -/
theorem mom7_treeWeight_tsum_le (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)), (∀ j < k, 1 ≤ L j) →
      ∑' t : Mom7Tree L k Q, ENNReal.ofReal (mom7TreeWeight L k Q t) ≤ 1
  | 0, Q, _ => by
    change ∑' _ : PUnit.{1}, ENNReal.ofReal 1 ≤ 1
    rw [tsum_fintype]
    simp
  | k + 1, Q, h => by
    have hL := h k k.lt_succ_self
    change ∑' t : (Σ f : (∀ U : Q, Fin 2 → Mom7ValidLeg (fun j => (L k : ℤ) * U.1 j) (L k)),
        Mom7Tree L k (mom7Kids Q fun U a => (f U a).1)),
      ENNReal.ofReal ((∏ U, ∏ a, mom7LegWeight (L k) (t.1 U a).1) *
        mom7TreeWeight L k _ t.2) ≤ 1
    rw [ENNReal.tsum_sigma']
    have hstep (f : ∀ U : Q, Fin 2 → Mom7ValidLeg (fun j => (L k : ℤ) * U.1 j) (L k)) :
        ∑' t : Mom7Tree L k (mom7Kids Q fun U a => (f U a).1),
          ENNReal.ofReal ((∏ U, ∏ a, mom7LegWeight (L k) (f U a).1) *
            mom7TreeWeight L k _ t) ≤
          ∏ U, ∏ a, ENNReal.ofReal (mom7LegWeight (L k) (f U a).1) := by
      have h0 : 0 ≤ ∏ U, ∏ a, mom7LegWeight (L k) (f U a).1 :=
        prod_nonneg fun _ _ => prod_nonneg fun _ _ => (mom7_legWeight_pos hL _).le
      simp_rw [ENNReal.ofReal_mul h0]
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (mom7_treeWeight_tsum_le L k _
        fun j hj => h j (hj.trans k.lt_succ_self)) bot_le).trans_eq ?_
      rw [mul_one, ENNReal.ofReal_prod_of_nonneg fun _ _ =>
        prod_nonneg fun _ _ => (mom7_legWeight_pos hL _).le]
      exact prod_congr rfl fun U _ =>
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (mom7_legWeight_pos hL _).le
    refine (ENNReal.tsum_le_tsum hstep).trans ?_
    refine (mom7_tsum_pi_le (fun (U : Q) (g : Fin 2 → Mom7ValidLeg _ (L k)) =>
      ∏ a, ENNReal.ofReal (mom7LegWeight (L k) (g a).1))).trans ?_
    refine prod_le_one fun U _ => ?_
    refine (mom7_tsum_pi_le (fun (_ : Fin 2) (l : Mom7ValidLeg _ (L k)) =>
      ENNReal.ofReal (mom7LegWeight (L k) l.1))).trans ?_
    exact prod_le_one fun _ _ => mom7_legWeight_tsum_le _ hL

/-- There are no cubes above the top level. -/
theorem mom7_treeCells_of_lt (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q) (i : ℕ), k < i →
      mom7TreeCells L k Q t i = ∅
  | 0, _, _, _, h => ite_eq_right h.ne'
  | k + 1, _, t, i, h =>
    (ite_eq_right h.ne').trans (mom7_treeCells_of_lt L k _ t.2 i (k.lt_succ_self.trans h))

/-- The cubes of the top level are `Q`. -/
theorem mom7_treeCells_top (L : ℕ → ℕ) (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q) :
    mom7TreeCells L k Q t k = Q := by
  cases k <;> exact ite_eq_left rfl

/-- **The legs determine the children**: the cubes of level `i` are the cells of the legs of the
cubes of level `i + 1`. -/
theorem mom7_treeCells_children (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q) (i : ℕ), i < k →
      mom7TreeCells L k Q t i =
        (mom7TreeCells L k Q t (i + 1)).biUnion fun U =>
          univ.biUnion fun a => (mom7LegCells (mom7TreeLeg L k Q t (i + 1) U a)).toFinset
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, Q, t, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hi | rfl
    · have h1 : i ≠ k + 1 := h.ne
      have h2 : i + 1 ≠ k + 1 := by omega
      simp only [mom7TreeCells, mom7TreeLeg, ite_eq_right h1, ite_eq_right h2]
      exact mom7_treeCells_children L k _ t.2 i hi
    · simp only [mom7TreeCells, mom7TreeLeg, ite_eq_right h.ne, ite_true]
      rw [mom7_treeCells_top, mom7Kids]
      ext y
      simp only [mem_biUnion, mem_attach, true_and, mem_univ]
      constructor
      · rintro ⟨U, a, ha⟩
        exact ⟨U.1, U.2, a, by rwa [dite_eq_left U.2]⟩
      · rintro ⟨U, hU, a, ha⟩
        exact ⟨⟨U, hU⟩, a, by rwa [dite_eq_left hU] at ha⟩

/-- The legs of a cube of level `i ≥ 1` are legs of that cube. -/
theorem mom7_treeLeg_valid (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q) (i : ℕ), 1 ≤ i →
      ∀ U ∈ mom7TreeCells L k Q t i, ∀ a,
        Mom7LegValid (fun j => (L (i - 1) : ℤ) * U j) (L (i - 1)) (mom7TreeLeg L k Q t i U a)
  | 0, _, _, i, hi, U, hU, _ => by
    rw [mom7_treeCells_of_lt L 0 _ _ i hi] at hU
    exact absurd hU (notMem_empty _)
  | k + 1, Q, t, i, hi, U, hU, a => by
    by_cases h : i = k + 1
    · subst h
      have hU' : U ∈ Q := by rwa [mom7_treeCells_top] at hU
      simp only [mom7TreeLeg, ite_true, dite_eq_left hU', Nat.add_sub_cancel]
      exact (t.1 ⟨U, hU'⟩ a).2
    · simp only [mom7TreeLeg, ite_eq_right h]
      simp only [mom7TreeCells, ite_eq_right h] at hU
      exact mom7_treeLeg_valid L k _ t.2 i hi U hU a

/-- The tree weight is the product of the weights of all legs of all levels. -/
theorem mom7_treeWeight_eq_prod (L : ℕ → ℕ) :
    ∀ (k : ℕ) (Q : Finset (Fin d → ℤ)) (t : Mom7Tree L k Q),
      mom7TreeWeight L k Q t =
        ∏ i ∈ Icc 1 k, ∏ U ∈ mom7TreeCells L k Q t i, ∏ a,
          mom7LegWeight (L (i - 1)) (mom7TreeLeg L k Q t i U a)
  | 0, _, _ => by simp [mom7TreeWeight]
  | k + 1, Q, t => by
    rw [prod_Icc_succ_top (Nat.le_add_left 1 k)]
    refine (mul_comm (∏ U, ∏ a, mom7LegWeight (L k) (t.1 U a).1)
      (mom7TreeWeight L k _ t.2)).trans ?_
    rw [mom7_treeWeight_eq_prod L k _ t.2]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have h : i ≠ k + 1 := by
        have := (Finset.mem_Icc.1 hi).2
        omega
      simp only [mom7TreeCells, mom7TreeLeg, ite_eq_right h]
    · rw [mom7_treeCells_top, Nat.add_sub_cancel, ← prod_attach Q]
      refine prod_congr rfl fun U _ => prod_congr rfl fun a _ => ?_
      simp only [mom7TreeLeg, ite_true, dite_eq_left U.2]

end IsotropicDrift.Moments7

end
