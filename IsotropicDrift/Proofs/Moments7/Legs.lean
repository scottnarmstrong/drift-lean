/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The legs of a comparison record and their weights (Section 14)

A *leg* is empty or is given by its first cell and its successive steps in `{-1,0,1}^d ∖ {0}`.
A cube is described in the grid units of its child level by an integer centre `a` and an integer
ratio `ℓ = L_U`; the first cell lies in `2.6U` (`10 |f - a|_∞ + 5 ≤ 13 ℓ`) and all cells of the
leg stay in `2.5U` (`4 |y - a|_∞ + 2 ≤ 5 ℓ`). An empty leg has weight `1/2` and a leg of `k`
cells has weight `(1/2) (3ℓ)^{-d} 3^{-dk}`; the weights of each leg slot sum to at most one.
-/

public section

open Finset
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {d : ℕ}

/-- A step of a walk: an element of `{-1,0,1}^d ∖ {0}`, encoded in `Fin 3` with centre `1`. -/
@[expose] def Mom7Step (d : ℕ) : Type := {s : Fin d → Fin 3 // s ≠ fun _ => 1}

instance : Fintype (Mom7Step d) :=
  inferInstanceAs (Fintype {s : Fin d → Fin 3 // s ≠ fun _ => 1})

/-- The displacement of a step, in cell units. -/
@[expose] def mom7StepVec (s : Mom7Step d) : Fin d → ℤ := fun k => ((s.1 k : ℕ) : ℤ) - 1

/-- There are `3^d - 1` steps. -/
theorem mom7_card_step : Fintype.card (Mom7Step d) = 3 ^ d - 1 := by
  have h : Fintype.card (Mom7Step d) =
      Fintype.card {s : Fin d → Fin 3 // ¬ s = fun _ => 1} := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- A leg: empty, or its first cell and its successive steps. -/
abbrev Mom7Leg (d : ℕ) : Type := Option ((Fin d → ℤ) × List (Mom7Step d))

/-- The cells of a leg, in the order visited (with multiplicity). -/
@[expose] def mom7LegCells : Mom7Leg d → List (Fin d → ℤ)
  | none => []
  | some p => p.2.scanl (fun x s => x + mom7StepVec s) p.1

/-- The number of cells of a leg, counted with multiplicity. -/
@[expose] def mom7LegLength : Mom7Leg d → ℕ
  | none => 0
  | some p => p.2.length + 1

/-- The number of listed cells is the length of the leg. -/
theorem mom7_length_legCells (l : Mom7Leg d) : (mom7LegCells l).length = mom7LegLength l := by
  cases l with
  | none => rfl
  | some p => exact List.length_scanl

/-- A leg of the cube with centre `a` and ratio `ℓ`: first cell in `2.6U`, all cells in
`2.5U` (Section 14). -/
@[expose] def Mom7LegValid (a : Fin d → ℤ) (ℓ : ℕ) (l : Mom7Leg d) : Prop :=
  (∀ p ∈ l, ∀ k, 10 * |p.1 k - a k| + 5 ≤ 13 * (ℓ : ℤ)) ∧
    ∀ y ∈ mom7LegCells l, ∀ k, 4 * |y k - a k| + 2 ≤ 5 * (ℓ : ℤ)

/-- The legs of the cube with centre `a` and ratio `ℓ`. -/
abbrev Mom7ValidLeg (a : Fin d → ℤ) (ℓ : ℕ) : Type := {l : Mom7Leg d // Mom7LegValid a ℓ l}

/-- The empty leg of any cube. -/
@[expose] def mom7EmptyLeg (a : Fin d → ℤ) (ℓ : ℕ) : Mom7ValidLeg a ℓ :=
  ⟨none, by simp [Mom7LegValid, mom7LegCells]⟩

/-- The weight of a leg of a cube with ratio `ℓ` (Section 14). -/
@[expose] noncomputable def mom7LegWeight (ℓ : ℕ) (l : Mom7Leg d) : ℝ :=
  if mom7LegLength l = 0 then 1 / 2
  else (1 / 2) * ((3 * (ℓ : ℝ)) ^ d)⁻¹ * ((3 : ℝ) ^ (d * mom7LegLength l))⁻¹

/-- Leg weights are positive. -/
theorem mom7_legWeight_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (l : Mom7Leg d) : 0 < mom7LegWeight ℓ l := by
  have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  unfold mom7LegWeight
  split <;> positivity

/-- Summing a function of the length over all lists. -/
private theorem mom7_tsum_list {α : Type*} [Fintype α] (c : ℕ → ℝ≥0∞) :
    ∑' l : List α, c l.length = ∑' n : ℕ, (Fintype.card α : ℝ≥0∞) ^ n * c n := by
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq (fun l => c l.length), ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  have h (f : Fin n → α) : c ((List.equivSigmaTuple (α := α)).symm ⟨n, f⟩).length = c n := by
    change c (List.ofFn f).length = c n
    rw [List.length_ofFn]
  simp only [h]
  rw [tsum_fintype, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]

/-- The step sequences after a fixed first cell carry total weight one. -/
private theorem mom7_tsum_steps (d : ℕ) :
    ∑' l : List (Mom7Step d),
      ENNReal.ofReal (((3 : ℝ) ^ (d * (l.length + 1)))⁻¹) = 1 := by
  rw [mom7_tsum_list (fun n => ENNReal.ofReal (((3 : ℝ) ^ (d * (n + 1)))⁻¹))]
  set t : ℝ := ((3 : ℝ) ^ d)⁻¹ with ht
  set q : ℝ := 1 - t with hq
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ h3
  have hq0 : 0 ≤ q := by rw [hq]; linarith only [ht1]
  have hq1 : q < 1 := by rw [hq]; linarith only [ht0]
  have hcard : (Fintype.card (Mom7Step d) : ℝ) = (3 : ℝ) ^ d - 1 := by
    rw [mom7_card_step, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    ring
  have hterm (n : ℕ) : (Fintype.card (Mom7Step d) : ℝ≥0∞) ^ n *
      ENNReal.ofReal (((3 : ℝ) ^ (d * (n + 1)))⁻¹) = ENNReal.ofReal (t * q ^ n) := by
    have hqt : q = (Fintype.card (Mom7Step d) : ℝ) * t := by
      rw [hcard, hq, ht, sub_mul, one_mul, mul_inv_cancel₀ (by positivity)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), hqt, mul_pow, pow_mul, ← inv_pow, ← ht, pow_succ]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ht0.le (pow_nonneg hq0 n))
    ((summable_geometric_of_lt_one hq0 hq1).mul_left t), tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, show 1 - q = t by rw [hq]; ring,
    mul_inv_cancel₀ ht0.ne', ENNReal.ofReal_one]

/-- The first cells of a leg slot: at most `(3ℓ)^d` of them. -/
private theorem mom7_first_cells {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin d → ℤ) :
    ∃ F : Finset (Fin d → ℤ), (∀ f, (∀ k, 10 * |f k - a k| + 5 ≤ 13 * (ℓ : ℤ)) → f ∈ F) ∧
      (F.card : ℝ) ≤ (3 * (ℓ : ℝ)) ^ d := by
  set n : ℤ := (13 * (ℓ : ℤ) - 5) / 10 with hn
  refine ⟨Fintype.piFinset fun k => Icc (a k - n) (a k + n), fun f hf => ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro k
    have h := hf k
    have h' : |f k - a k| ≤ n := by omega
    rw [abs_le] at h'
    rw [Finset.mem_Icc]
    omega
  · have hc (k : Fin d) : ((Icc (a k - n) (a k + n)).card : ℝ) ≤ 3 * (ℓ : ℝ) := by
      have h : (Icc (a k - n) (a k + n)).card ≤ 3 * ℓ := by
        rw [Int.card_Icc]
        omega
      exact_mod_cast h
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => hc k).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]

/-- **The weights of one leg slot sum to at most one** (Section 14). -/
theorem mom7_legWeight_tsum_le (a : Fin d → ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑' l : Mom7ValidLeg a ℓ, ENNReal.ofReal (mom7LegWeight ℓ l.1) ≤ 1 := by
  classical
  obtain ⟨F, hF, hcard⟩ := mom7_first_cells hℓ a
  let g : Option (F × List (Mom7Step d)) → ℝ≥0∞ := fun o =>
    ENNReal.ofReal (mom7LegWeight ℓ (o.map fun p => ((p.1 : Fin d → ℤ), p.2)))
  let e : Mom7ValidLeg a ℓ → Option (F × List (Mom7Step d)) := fun l =>
    l.1.pmap (fun p (hp : p ∈ l.1) => (⟨p.1, hF _ (l.2.1 p hp)⟩, p.2)) (fun _ h => h)
  have he (l : Mom7ValidLeg a ℓ) : (e l).map (fun p => ((p.1 : Fin d → ℤ), p.2)) = l.1 := by
    obtain ⟨l, hl⟩ := l
    cases l <;> rfl
  have hinj : Function.Injective e := fun x y h => by
    apply Subtype.ext
    rw [← he x, ← he y, h]
  have hge (l : Mom7ValidLeg a ℓ) : ENNReal.ofReal (mom7LegWeight ℓ l.1) = g (e l) := by
    simp only [g, he]
  simp_rw [hge]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hinj g).trans ?_
  have hsplit : ∑' o, g o = g none + ∑' p : F × List (Mom7Step d), g (some p) := by
    rw [← (Equiv.optionEquivSumPUnit.{0} (F × List (Mom7Step d))).symm.tsum_eq g,
      Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
    congr 1
    simp
  have hnone : g none = ENNReal.ofReal (1 / 2) := by
    simp [g, mom7LegWeight, mom7LegLength]
  have h3 : (0 : ℝ) < (3 * (ℓ : ℝ)) ^ d := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity
  set c : ℝ := (1 / 2) * ((3 * (ℓ : ℝ)) ^ d)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hsome (p : F × List (Mom7Step d)) : g (some p) =
      ENNReal.ofReal c * ENNReal.ofReal (((3 : ℝ) ^ (d * (p.2.length + 1)))⁻¹) := by
    rw [← ENNReal.ofReal_mul hc0]
    simp [g, mom7LegWeight, mom7LegLength, hc]
  have hsum : ∑' p : F × List (Mom7Step d), g (some p) = (F.card : ℝ≥0∞) * ENNReal.ofReal c := by
    simp_rw [hsome]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, mom7_tsum_steps, mul_one]
    rw [tsum_fintype, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [hsplit, hnone, hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hc0),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_right hcard hc0
  have h' : (3 * (ℓ : ℝ)) ^ d * c = 1 / 2 := by
    rw [hc, mul_left_comm, mul_inv_cancel₀ h3.ne', mul_one]
  linarith only [h, h']

end IsotropicDrift.Moments7

end
