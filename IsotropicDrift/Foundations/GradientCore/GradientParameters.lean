/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The dimension-dependent parameters in the distribution proof -/

public section

open Filter

namespace IsotropicDrift.Foundations.GradientCore

open Construction

/-- The choices of ψ and K at Section 8. Both depend only
on the dimension and the two dimensional harmonic comparison constants. -/
theorem exists_harmonic_scale_parameters {d : ℕ} (hd : 3 ≤ d) {Cₕ Cᵦ : ℝ}
    (hCₕ : 0 ≤ Cₕ) (hCᵦ : 0 < Cᵦ) :
    let ν : ℝ := 1 / (100 * d)
    ∃ ψ K : ℝ, 0 < ψ ∧ ψ ≤ 1 / 8 ∧ Cₕ + 1 ≤ ψ ^ (-ν) ∧
      1 ≤ K ∧ 1 / etaExt d ≤ K ∧
      Cᵦ * K ^ (-1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (10 * ψ / 3) ^ ((d : ℝ) / 2) := by
  dsimp only
  let ν : ℝ := 1 / (100 * d)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hν : 0 < ν := by dsimp [ν]; positivity
  let p := ((Cₕ + 1)⁻¹) ^ ν⁻¹
  let ψ := min (1 / 8) p
  have hC : 0 < Cₕ + 1 := by linarith only [hCₕ]
  have hp : 0 < p := by dsimp [p]; positivity
  have hψ : 0 < ψ := lt_min (by norm_num) hp
  have hψ₁ : ψ ≤ 1 / 8 := min_le_left _ _
  have hψcost : Cₕ + 1 ≤ ψ ^ (-ν) := by
    have h := Real.rpow_le_rpow_of_nonpos hψ (min_le_right (1 / 8) p) (neg_nonpos.mpr hν.le)
    have hp' : p ^ (-ν) = Cₕ + 1 := by
      rw [Real.rpow_neg hp.le, show p ^ ν = (Cₕ + 1)⁻¹ from
        Real.rpow_inv_rpow (inv_nonneg.mpr hC.le) hν.ne', inv_inv]
    exact h.trans_eq' hp'
  let X := (10 * ψ / 3) ^ ((d : ℝ) / 2)
  let b := X / (4 * Cᵦ)
  have hX : 0 < X := by dsimp [X]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let K := max (max 1 (1 / etaExt d)) ((b⁻¹) ^ (4 : ℝ))
  have hK := (le_max_left (1 : ℝ) (1 / etaExt d)).trans (le_max_left _ ((b⁻¹) ^ (4 : ℝ)))
  have hKsmall : K ^ (-1 / 4 : ℝ) ≤ b := by
    have hnum : (-1 / 4 : ℝ) = -(4 : ℝ)⁻¹ := by norm_num
    rw [hnum]
    have hpow : ((b⁻¹) ^ (4 : ℝ)) ^ (-(4 : ℝ)⁻¹) = b := by
      rw [Real.rpow_neg (Real.rpow_nonneg (inv_nonneg.mpr hb.le) _),
        Real.rpow_rpow_inv (inv_nonneg.mpr hb.le) (by norm_num), inv_inv]
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (inv_pos.mpr hb) _) (le_max_right _ _)
      (by norm_num)
  refine ⟨ψ, K, hψ, hψ₁, hψcost, hK, (le_max_right 1 _).trans (le_max_left _ _), ?_⟩
  refine (mul_le_mul_of_nonneg_left hKsmall hCᵦ.le).trans_eq ?_
  change Cᵦ * (X / (4 * Cᵦ)) = 1 / 4 * X
  field_simp [hCᵦ.ne']

/-- The choices of A-star, epsilon and gamma at Section 8. The coefficients are the weak-type and covering constants from
the local witness bounds and the algebraic threshold A₀ = A-star ε^(-2ν). -/
theorem exists_witness_parameters (d : ℕ) {K G Cₕ Cᵦ : ℝ} (hK : 0 < K)
    (hG : 0 < G) (hCᵦ : 0 < Cᵦ) :
    ∃ Astar ε γ : ℝ,
      (3 : ℝ) ^ d < Astar ∧ 4 * (4 : ℝ) ^ d * G ^ 2 ≤ Astar ∧ 16 * (Cₕ * G) ^ 2 ≤ Astar ∧
      0 < ε ∧ ε ≤ min (1 / 100) (1 / K) ∧
      (8 * (5 : ℝ) ^ d * Astar ^ (2 * d) *
        ((3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar)) *
        ε ^ (23 / 50 : ℝ) ≤ 1 ∧
      0 < γ ∧ γ ≤ 1 ∧
      let ν : ℝ := 1 / (100 * d)
      let A := Astar * ε ^ (-2 * ν)
      (8 * (5 : ℝ) ^ d * A ^ (2 * d) * (8 * (48 : ℝ) ^ d / A)) * γ ≤ 1 := by
  let Astar : ℝ := max ((3 : ℝ) ^ d + 1) (max (4 * (4 : ℝ) ^ d * G ^ 2) (16 * (Cₕ * G) ^ 2))
  have hA : (3 : ℝ) ^ d < Astar := (lt_add_one _).trans_le (le_max_left _ _)
  have hA₀ : 0 < Astar := (by positivity : (0 : ℝ) < 3 ^ d).trans hA
  let P := 8 * (5 : ℝ) ^ d * Astar ^ (2 * d) *
    ((3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar)
  have hP : 0 < P := by dsimp only [P]; positivity
  let ε := min (min (1 / 100) (1 / K)) (P⁻¹ ^ ((23 / 50 : ℝ)⁻¹))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεbudget : P * ε ^ (23 / 50 : ℝ) ≤ 1 := by
    have hpow' : ε ^ (23 / 50 : ℝ) ≤ P⁻¹ := by
      rw [← Real.rpow_inv_rpow (inv_nonneg.mpr hP.le) (by norm_num : (23 / 50 : ℝ) ≠ 0)]
      exact Real.rpow_le_rpow hε.le (min_le_right _ _) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow' hP.le).trans_eq (mul_inv_cancel₀ hP.ne')
  let ν : ℝ := 1 / (100 * d)
  let A := Astar * ε ^ (-2 * ν)
  have hAx : 0 < A := by dsimp only [A]; positivity
  let Q := 8 * (5 : ℝ) ^ d * A ^ (2 * d) * (8 * (48 : ℝ) ^ d / A)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let γ := min 1 Q⁻¹
  have hγ : 0 < γ := lt_min zero_lt_one (inv_pos.mpr hQ)
  refine ⟨Astar, ε, γ, hA, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), hε, min_le_left _ _, hεbudget, hγ,
    min_le_left _ _, ?_⟩
  change Q * γ ≤ 1
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le).trans_eq (mul_inv_cancel₀ hQ.ne')

end IsotropicDrift.Foundations.GradientCore

end
