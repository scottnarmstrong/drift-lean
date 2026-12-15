/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.Excess.StageScales
import IsotropicDrift.Proofs.Excess.StageGauge
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # `∑ ‖log χ_j‖_∞ < log 2` (Section 14)

From the bound clause of `p.update(a)` (the statement `update_a`, Section 4)
`‖χ - 1‖_∞ + ‖1_{V_ext} 𝕛'‖_∞ ≤ Λ_n M_g`, with `Λ_n M_g ≤ r_n^{-τ/2} ε_n` (Section 12), and the
geometric decay `ε_{n+1} ≤ ε_n / 2`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem opNormLe_nonneg' (hd : 0 < d) {M : PDE.Mat d} {B : ℝ} (h : OpNormLe M B) :
    0 ≤ B := by
  let e : PDE.Vec d := fun i => if i = ⟨0, hd⟩ then 1 else 0
  have he : 0 < PDE.vecEuclideanNorm e := by
    have : e ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨0, hd⟩
      simp [e] at this
    exact (PDE.vecEuclideanNorm_pos_iff.mpr this)
  have := h e
  exact nonneg_of_mul_nonneg_left ((PDE.vecEuclideanNorm_nonneg _).trans this) he

private theorem abs_log_le_two_mul {y : ℝ} (hy : 0 < y) (h : |y - 1| ≤ 1 / 2) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.one_sub_inv_le_log_of_pos hy
  have hy2 : 1 / 2 ≤ y := by linarith only [(abs_le.mp h).1]
  have h3 : 1 - y⁻¹ = (y - 1) / y := by field_simp
  rw [h3] at h2
  rw [abs_le]
  have hd : |(y - 1) / y| ≤ 2 * |y - 1| := by
    rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]
    nlinarith only [abs_nonneg (y - 1), hy2]
  constructor
  · have := (abs_le.mp hd).1
    linarith only [h2, this]
  · have := le_abs_self (y - 1)
    nlinarith only [h1, this, abs_nonneg (y - 1)]

/-- (Section 14) `∑_j ‖log χ_j‖_∞ < log 2`. `hχ` is the bound clause of `p.update(a)`
(statement `update_a`) for `χ_n = ρ'_{n+1} / ρ_n` and `𝕛'_n`; `hvol` says that `V_ext` has positive
volume (so that the operator bound `B` of the clause is nonnegative, as a norm); `hS` and `heps`
are the scale conditions (Section 12 and `ε_{n+1} ≤ ε_n/2`). -/
theorem chi_log_sum {p : ConstructionParams d} {A B cNext : ℝ} (hd : 3 ≤ d)
    (hS : StageScales p.S A B p.E.cDepth cNext)
    (heps : ∀ n, p.S.eps (n + 1) ≤ p.S.eps n / 2)
    (labels : ℕ → Set (Label d)) (hvol : ∀ n, 0 < volume (Vext p (labels n)))
    (χ : ℕ → PDE.Vec d → ℝ) (J : ℕ → PDE.Vec d → PDE.Mat d)
    (hχ : ∀ n, (∀ x, 0 < χ n x) ∧ ∃ a b : ℝ, (∀ x, |χ n x - 1| ≤ a) ∧
      (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ Vext p (labels n) → OpNormLe (J n x) b) ∧
      a + b ≤ p.E.cDepth ^ (n + 1) * Mg p n) :
    ∃ l : ℕ → ℝ, (∀ n x, |Real.log (χ n x)| ≤ l n) ∧ Summable l ∧ ∑' n, l n < Real.log 2 := by
  have hd0 : 0 < d := by omega
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 (n : ℕ) : 1 ≤ p.S.r n := scale_one_le_r p.S n
  have heps0 (n : ℕ) : 0 ≤ p.S.eps n := by
    unfold ScaleParameters.eps
    exact div_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (hr1 n)).le _) (by norm_num)
  -- `ε_n ≤ ε_0 / 2^n`
  have hdecay : ∀ n : ℕ, p.S.eps n ≤ p.S.eps 0 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc p.S.eps (n + 1) ≤ p.S.eps n / 2 := heps n
        _ ≤ p.S.eps 0 * (1 / 2) ^ n / 2 := by linarith only [ih]
        _ = _ := by rw [pow_succ]; ring
  have heps0le : p.S.eps 0 ≤ 1 / 10 ^ 4 := by
    unfold ScaleParameters.eps
    have : p.S.r 0 ^ (-p.K.tau p.α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hr1 0) (by linarith only [hτ])
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    exact this
  -- the bound `|χ_n - 1| ≤ ε_n`
  have hchi : ∀ n x, |χ n x - 1| ≤ p.S.eps n := by
    intro n x
    obtain ⟨_, a, b, ha, hb, hab⟩ := hχ n
    have hmeas : MeasurableSet (Vext p (labels n)) := isClosed_closure.measurableSet.compl
    obtain ⟨x₀, hx₀, hx₀'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hvol n).ne'
      ((ae_restrict_iff' hmeas).mpr hb)
    have hb0 : 0 ≤ b := opNormLe_nonneg' hd0 hx₀'
    have hdm := StageScales.depth_Mg_le hd hS n
    have hrn : p.S.r n ^ (-p.K.tau p.α / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hr1 n) (by linarith only [hτ])
    have : p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n ≤ p.S.eps n :=
      mul_le_of_le_one_left (heps0 n) hrn
    linarith only [ha x, hab, hdm, this, hb0]
  refine ⟨fun n => 2 * (p.S.eps 0 * (1 / 2) ^ n), ?_, ?_, ?_⟩
  · intro n x
    have h1 := hchi n x
    have h2 : p.S.eps n ≤ p.S.eps 0 * (1 / 2) ^ n := hdecay n
    have h3 : |χ n x - 1| ≤ 1 / 2 := by
      have : p.S.eps n ≤ p.S.eps 0 := (hdecay n).trans
        (mul_le_of_le_one_right (heps0 0) (pow_le_one₀ (by norm_num) (by norm_num)))
      linarith only [h1, this, heps0le]
    have := abs_log_le_two_mul ((hχ n).1 x) h3
    linarith only [this, h1, h2]
  · exact (summable_geometric_two.mul_left _).mul_left 2
  · rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    have := Real.log_two_gt_d9
    nlinarith only [heps0le, this]

end IsotropicDrift.Construction

end
