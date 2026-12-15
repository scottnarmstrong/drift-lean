/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The product of the stage factors (Section 14)

If `ρ_j = χ_j g_j ρ_{j-1}` on a set `S` with `|log χ_j| ≤ l_j` and `g_j^{±1} ≤ Z_j`, then
`M_t ≤ e^{∑ l_j} M_b ∏_{b<j≤t} Z_j` for `M_j = sup_S (ρ_j ∨ ρ_j⁻¹)`.
-/

public section

open Finset
open scoped ENNReal

namespace IsotropicDrift.Moments1

/-- `M_j = sup_S (ρ_j ∨ ρ_j⁻¹)` in `ℝ≥0∞`. -/
@[expose] noncomputable def sup_osc {X : Type*} (S : Set X) (ρ : X → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ S, ENNReal.ofReal (max (ρ x) (ρ x)⁻¹)

/-- One stage: `M_j ≤ e^{l_j} Z_j M_{j-1}`. -/
theorem sup_osc_step {X : Type*} {S : Set X} {ρ ρ' χ g : X → ℝ} {l : ℝ} {Z : ℝ≥0∞}
    (hρ : ∀ x ∈ S, 0 < ρ x) (hχ : ∀ x ∈ S, 0 < χ x ∧ |Real.log (χ x)| ≤ l)
    (hg : ∀ x ∈ S, 0 < g x ∧ ENNReal.ofReal (g x) ≤ Z ∧ ENNReal.ofReal (g x)⁻¹ ≤ Z)
    (hrel : ∀ x ∈ S, ρ' x = χ x * g x * ρ x) :
    sup_osc S ρ' ≤ ENNReal.ofReal (Real.exp l) * Z * sup_osc S ρ := by
  unfold sup_osc
  refine iSup₂_le fun x hx => ?_
  obtain ⟨hχ0, hχl⟩ := hχ x hx
  obtain ⟨hg0, hgZ, hgZ'⟩ := hg x hx
  have hρx := hρ x hx
  have hχb : ENNReal.ofReal (χ x) ≤ ENNReal.ofReal (Real.exp l) := by
    apply ENNReal.ofReal_le_ofReal
    calc χ x = Real.exp (Real.log (χ x)) := (Real.exp_log hχ0).symm
      _ ≤ _ := Real.exp_le_exp.mpr (abs_le.mp hχl).2
  have hχb' : ENNReal.ofReal (χ x)⁻¹ ≤ ENNReal.ofReal (Real.exp l) := by
    apply ENNReal.ofReal_le_ofReal
    have : (χ x)⁻¹ = Real.exp (-Real.log (χ x)) := by rw [Real.exp_neg, Real.exp_log hχ0]
    rw [this]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hχl).1])
  have hMρ : ENNReal.ofReal (ρ x) ≤ ⨆ y ∈ S, ENNReal.ofReal (max (ρ y) (ρ y)⁻¹) :=
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
      (le_iSup₂ (f := fun y _ => ENNReal.ofReal (max (ρ y) (ρ y)⁻¹)) x hx)
  have hMρ' : ENNReal.ofReal (ρ x)⁻¹ ≤ ⨆ y ∈ S, ENNReal.ofReal (max (ρ y) (ρ y)⁻¹) :=
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans
      (le_iSup₂ (f := fun y _ => ENNReal.ofReal (max (ρ y) (ρ y)⁻¹)) x hx)
  have key1 : ENNReal.ofReal (ρ' x) ≤ ENNReal.ofReal (Real.exp l) * Z *
      ⨆ y ∈ S, ENNReal.ofReal (max (ρ y) (ρ y)⁻¹) := by
    rw [hrel x hx, ENNReal.ofReal_mul (mul_pos hχ0 hg0).le, ENNReal.ofReal_mul hχ0.le]
    gcongr
  have key2 : ENNReal.ofReal (ρ' x)⁻¹ ≤ ENNReal.ofReal (Real.exp l) * Z *
      ⨆ y ∈ S, ENNReal.ofReal (max (ρ y) (ρ y)⁻¹) := by
    rw [hrel x hx, mul_inv, mul_inv,
      ENNReal.ofReal_mul (mul_pos (inv_pos.mpr hχ0) (inv_pos.mpr hg0)).le,
      ENNReal.ofReal_mul (inv_pos.mpr hχ0).le]
    gcongr
  rcases max_cases (ρ' x) (ρ' x)⁻¹ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact key1
  · rw [h]; exact key2

/-- The stages `b+1, …, t`: `M_t ≤ e^{∑ l_j} (∏ Z_j) M_b`; the stage hypotheses are only needed
for the dates `b < j ≤ t`. -/
theorem sup_osc_chain {X : Type*} {S : Set X} {ρ χ g : ℕ → X → ℝ} {l : ℕ → ℝ}
    {Z : ℕ → ℝ≥0∞} (b t : ℕ)
    (hρ : ∀ j, j ≤ t → ∀ x, x ∈ S → 0 < ρ j x)
    (hχ : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S → 0 < χ j x ∧ |Real.log (χ j x)| ≤ l j)
    (hg : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S →
      0 < g j x ∧ ENNReal.ofReal (g j x) ≤ Z j ∧ ENNReal.ofReal (g j x)⁻¹ ≤ Z j)
    (hrel : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S → ρ j x = χ j x * g j x * ρ (j - 1) x)
    (hbt : b ≤ t) :
    sup_osc S (ρ t) ≤ ENNReal.ofReal (Real.exp (∑ j ∈ Ioc b t, l j)) *
      (∏ j ∈ Ioc b t, Z j) * sup_osc S (ρ b) := by
  induction t, hbt using Nat.le_induction with
  | base => simp
  | succ t hbt ih =>
    have hle : t ≤ t + 1 := Nat.le_succ t
    have ih' := ih (fun j hj => hρ j (hj.trans hle))
      (fun j h1 h2 => hχ j h1 (h2.trans hle)) (fun j h1 h2 => hg j h1 (h2.trans hle))
      (fun j h1 h2 => hrel j h1 (h2.trans hle))
    have hstep := sup_osc_step (S := S) (ρ := ρ t) (ρ' := ρ (t + 1)) (χ := χ (t + 1))
      (g := g (t + 1)) (l := l (t + 1)) (Z := Z (t + 1)) (fun x hx => hρ t hle x hx)
      (fun x hx => hχ (t + 1) (by omega) le_rfl x hx) (fun x hx => hg (t + 1) (by omega) le_rfl x hx)
      (fun x hx => by simpa using hrel (t + 1) (by omega) le_rfl x hx)
    rw [sum_Ioc_succ_top hbt, prod_Ioc_succ_top hbt, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    calc sup_osc S (ρ (t + 1)) ≤ ENNReal.ofReal (Real.exp (l (t + 1))) * Z (t + 1) * sup_osc S (ρ t) :=
          hstep
      _ ≤ ENNReal.ofReal (Real.exp (l (t + 1))) * Z (t + 1) *
          ((ENNReal.ofReal (Real.exp (∑ j ∈ Ioc b t, l j)) * ∏ j ∈ Ioc b t, Z j) *
            sup_osc S (ρ b)) := by gcongr
      _ = _ := by ring

/-- The form used by `last_hit_bound`: the stages `j < 9` carry the factor one and the factors
`e^{l_j}` multiply to at most `2`. -/
theorem sup_osc_hstep {X : Type*} {S : Set X} {ρ χ g : ℕ → X → ℝ} {l : ℕ → ℝ}
    {Z : ℕ → ℝ≥0∞} (b t : ℕ)
    (hρ : ∀ j, j ≤ t → ∀ x, x ∈ S → 0 < ρ j x)
    (hχ : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S → 0 < χ j x ∧ |Real.log (χ j x)| ≤ l j)
    (hg : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S →
      0 < g j x ∧ ENNReal.ofReal (g j x) ≤ Z j ∧ ENNReal.ofReal (g j x)⁻¹ ≤ Z j)
    (hrel : ∀ j, b < j → j ≤ t → ∀ x, x ∈ S → ρ j x = χ j x * g j x * ρ (j - 1) x)
    (hbt : b ≤ t) (hlsum : ∑ j ∈ Ioc b t, l j ≤ Real.log 2) (hZ1 : ∀ j, j < 9 → Z j = 1) :
    sup_osc S (ρ t) ≤ 2 * sup_osc S (ρ b) * ∏ j ∈ (Icc 9 t).filter (b < ·), Z j := by
  refine (sup_osc_chain b t hρ hχ hg hrel hbt).trans ?_
  have h2 : ENNReal.ofReal (Real.exp (∑ j ∈ Ioc b t, l j)) ≤ 2 := by
    calc _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
          calc Real.exp (∑ j ∈ Ioc b t, l j) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlsum
            _ = 2 := Real.exp_log (by norm_num))
      _ = 2 := by simp
  have hprod : ∏ j ∈ Ioc b t, Z j = ∏ j ∈ (Icc 9 t).filter (b < ·), Z j := by
    symm
    refine prod_subset ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Icc, mem_Ioc] at hj ⊢
      omega
    · intro j hj hnot
      simp only [mem_filter, mem_Icc, mem_Ioc] at hj hnot
      exact hZ1 j (by omega)
  rw [hprod]
  calc _ ≤ 2 * (∏ j ∈ (Icc 9 t).filter (b < ·), Z j) * sup_osc S (ρ b) := by gcongr
    _ = _ := by ring

end IsotropicDrift.Moments1

end
