/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.HomogeneousWitness
public import IsotropicDrift.Foundations.GradientCore.LocalDistributionSplit
import IsotropicDrift.Foundations.GradientCore.WitnessBudgets

/-! # The local good-lambda bound from the two harmonic comparisons -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem halve_budget {Q : ℝ} (hQ : 0 ≤ Q) :
    ENNReal.ofReal ((2 * Q)⁻¹) + ENNReal.ofReal ((2 * Q)⁻¹) = ENNReal.ofReal Q⁻¹ := by
  have h : 0 ≤ (2 * Q)⁻¹ := by positivity
  rw [← ENNReal.ofReal_add h h]
  congr 1
  rw [mul_inv, ← two_mul, ← mul_assoc]
  norm_num

private theorem ofReal_budget {x y z M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x * y * z ≤ M) :
    ENNReal.ofReal x * ENNReal.ofReal y * ENNReal.ofReal z ≤ ENNReal.ofReal M := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (mul_nonneg hx hy)]
  exact ENNReal.ofReal_le_ofReal h

/-- The local distribution estimate e.grad.local of Section 8.
The homogeneous and correction fields come from the Dirichlet decomposition
at Section 8. The small and large comparison fields are the instances of
e.grad.harm at eta = epsilon and eta = 1/K. -/
theorem local_distribution_of_harmonic_fields {ι : Type*} (hd : 3 ≤ d)
    (I : Finset ι) (c : ι → Vec d) (a : ι → ℝ) (k : ι → ℕ) (z : Vec d)
    {r ψ ε K ρ gap Cₕ Cᵦ Astar γ lam : ℝ}
    (hr : 0 < r) (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 8)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 1 ≤ K) (hgap₀ : 0 ≤ gap)
    (hρ : 2 * K + 1 ≤ ρ) (hρ' : 1 + 32 / ε ≤ ρ)
    (hcut : (obstacleCutoff I c a z : ℝ) < r)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ gap * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j))
    (hCₕ : 0 ≤ Cₕ) (hCᵦ : 0 ≤ Cᵦ) (hAstar : (3 : ℝ) ^ d < Astar)
     (hlam : 0 < lam)
    (u h w : Vec d → Vec d) (hh : MemVectorL2On (eBall z (16 * r)) h)
    (hw : MemVectorL2On (eBall z (16 * r)) w)
    (hsplit : ∀ y ∈ eBall z (16 * r), u y = h y + w y)
    (hhStart : Real.sqrt (ballEnergy h z (16 * r)).toReal ≤
      (2 * Real.sqrt ((2 : ℝ) ^ d)) * Real.sqrt lam)
    (hwStart : ballEnergy w z (16 * r) ≤ ENNReal.ofReal (2 * γ * lam)) :
    let ν : ℝ := 1 / (100 * d)
    let t₀ := (1 / 50 : ℝ) * ε * r / 64
    let u₀ := t₀ / 10
    let J := 1 + Real.log (500 * K) / |Real.log ψ|
    let G := (2 : ℝ) ^ d * (2 * Real.sqrt ((2 : ℝ) ^ d)) * 32000 ^ ν * ψ ^ (-(J + 1) * d / 2)
    let A := Astar * ε ^ (-2 * ν)
    let Φ₁ := (10 * ψ / 3) ^ ((d : ℝ) / 2)
    let Φ₂ := 4 * Cᵦ * ε ^ (1 / 4 : ℝ)
    let l := obstacleCutoff I c a
    let e := fun x s => Real.sqrt (ballEnergy h x (4 * s)).toReal
    gap * (500 * r) ≤ u₀ / K → gap * (1200 * r) ≤ ε * t₀ →
    Cₕ + 1 ≤ ψ ^ (-ν) →
    4 * (4 : ℝ) ^ d * G ^ 2 ≤ Astar → 16 * (Cₕ * G) ^ 2 ≤ Astar →
    (8 * (5 : ℝ) ^ d * Astar ^ (2 * d) *
      ((3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar)) *
      ε ^ (23 / 50 : ℝ) ≤ 1 →
    (8 * (5 : ℝ) ^ d * A ^ (2 * d) * (8 * (48 : ℝ) ^ d / A)) * γ ≤ 1 →
    (∀ x ∈ eBall z r, ∀ t : ℝ, (l x : ℝ) < t → r ≤ t →
      ballEnergy u x t ≤ ENNReal.ofReal ((3 : ℝ) ^ d * lam)) →
    (∀ x ∈ eBall z r, ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ s / K) →
      ∃ L : Vec d → Vec d,
        AEStronglyMeasurable L (volume.restrict (eBall x (6 * s / 5))) ∧
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e x s) ∧
        Real.sqrt (ballEnergy (fun y => h y - L y) x (6 * s / 5)).toReal ≤ Φ₁ * e x s) →
    (∀ x ∈ eBall z r, ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ ε * s) →
      ∃ L : Vec d → Vec d,
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e x s) ∧
        IntegrableOn (fun y => vecNormSq (h y - L y)) (eBall x (6 * s / 5)) ∧
        Real.sqrt (ballEnergy (fun y => h y - L y) x (6 * s / 5)).toReal ≤ Φ₂ * e x s) →
    volume (eBall z r ∩ {x | ENNReal.ofReal (A * lam) < truncatedBallMaximal u l x}) ≤
      ENNReal.ofReal ((4 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹) * volume (eBall z r) := by
  dsimp only
  intro hgap hgap' hψcost hhigh hsup hsmallBudget hforceBudget hlong hlarge hsmall
  let ν : ℝ := 1 / (100 * d)
  let t₀ := (1 / 50 : ℝ) * ε * r / 64
  let u₀ := t₀ / 10
  let J := 1 + Real.log (500 * K) / |Real.log ψ|
  let G := (2 : ℝ) ^ d * (2 * Real.sqrt ((2 : ℝ) ^ d)) * 32000 ^ ν * ψ ^ (-(J + 1) * d / 2)
  let A := Astar * ε ^ (-2 * ν)
  let T := A * lam / 16
  let E := G * ε ^ (-ν) * Real.sqrt lam
  let Q := 4 * (5 : ℝ) ^ d * A ^ (2 * d)
  let l := obstacleCutoff I c a
  let Φ₁ := (10 * ψ / 3) ^ ((d : ℝ) / 2)
  let Φ₂ := 4 * Cᵦ * ε ^ (1 / 4 : ℝ)
  have hdℝ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hAstar₀ : 0 < Astar := (by positivity : (0 : ℝ) < 3 ^ d).trans hAstar
  have hA : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hΦ₂ : 0 ≤ Φ₂ := by dsimp [Φ₂]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcost : Cₕ + (3 / (10 * ψ)) ^ ((d : ℝ) / 2) * Φ₁ ≤ ψ ^ (-ν) := by
    dsimp only [Φ₁]
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show 3 / (10 * ψ) * (10 * ψ / 3) = 1 by field_simp [hψ.ne'], Real.one_rpow]
    exact hψcost
  have hE : E ^ 2 = G ^ 2 * ε ^ (-2 * ν) * lam := by
    have hεn : (ε ^ (-ν)) ^ 2 = ε ^ (-2 * ν) := by
      rw [← Real.rpow_mul_natCast hε.le]
      congr 1
      norm_num
      ring
    dsimp only [E]
    rw [mul_pow, mul_pow, hεn, Real.sq_sqrt hlam.le]
  have hm : (4 : ℝ) ^ d * E ^ 2 ≤ 4 * T := by
    rw [hE]
    have hh' := mul_le_mul_of_nonneg_right hhigh
      (mul_nonneg (Real.rpow_nonneg hε.le (-2 * ν)) hlam.le)
    dsimp only [T, A]
    linarith only [hh']
  have hs : (Cₕ * E) ^ 2 ≤ T := by
    rw [mul_pow, hE]
    have hh' := mul_le_mul_of_nonneg_right hsup
      (mul_nonneg (Real.rpow_nonneg hε.le (-2 * ν)) hlam.le)
    rw [mul_pow] at hh'
    dsimp only [T, A]
    linarith only [hh']
  have hu₀ : r / u₀ = 32000 / ε := by
    dsimp only [u₀, t₀]
    field_simp [hε.ne', hr.ne']
    norm_num
  have hG : ψ ^ (-(J + 1) * d / 2) * (r / u₀) ^ ν * (2 : ℝ) ^ d *
      Real.sqrt (ballEnergy h z (16 * r)).toReal ≤ E := by
    refine (mul_le_mul_of_nonneg_left hhStart (by positivity)).trans_eq ?_
    rw [hu₀, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 32000) hε.le,
      div_eq_mul_inv]
    dsimp only [E, G]
    rw [Real.rpow_neg hε.le]
    ring
  have hvolH := volume_homogeneous_witness_le I c a k z hr hψ hψ₁ hν hε hε₁ hK hgap₀ hρ hρ'
    hcut hcross hsame hCₕ hΦ₂ hcost hT hm hs h hh hgap hgap' hG hlarge hsmall
  have hb : (3 : ℝ) ^ d ≤ A := by
    have hεp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁
      (show -2 * ν ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) hν)
    exact hAstar.le.trans (le_mul_of_one_le_right hAstar₀.le hεp)
  have ht4 : 4 * ENNReal.ofReal T = ENNReal.ofReal (4 * T) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have ht16 : 4 * ENNReal.ofReal (4 * T) = ENNReal.ofReal (A * lam) := by
    rw [← ht4, ← mul_assoc, show (4 : ℝ≥0∞) * 4 = 16 by norm_num,
      ← ENNReal.ofReal_ofNat (n := 16), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
      show 16 * T = A * lam by dsimp [T]; ring]
  have hvol := volume_local_distribution_split u h w l z hr (by positivity : 0 < 4 * T)
    hh hw hsplit (fun x hx t hlt htr => (hlong x hx t hlt htr).trans
      (ht16 ▸ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb hlam.le)))
  rw [ht16] at hvol
  rw [← ht4] at hvol
  refine hvol.trans ?_
  have hW : ENNReal.ofReal ((3 : ℝ) ^ d / (4 * T)) *
      (volume (eBall z (16 * r)) * ballEnergy w z (16 * r)) ≤
      ENNReal.ofReal ((2 * Q)⁻¹) * volume (eBall z r) := by
    rw [volume_eBall_dilate z z hr (by norm_num : (0 : ℝ) < 16)]
    refine (mul_le_mul_right (mul_le_mul_right hwStart _) _).trans ?_
    have hb' := forcing_witness_budget d hA hlam hforceBudget
    have hc := ofReal_budget (by positivity : 0 ≤ (3 : ℝ) ^ d / (4 * T))
      (by positivity : (0 : ℝ) ≤ 16 ^ d) hb'
    have hq : (8 * (5 : ℝ) ^ d * A ^ (2 * d)) = 2 * Q := by dsimp [Q]; ring
    rw [hq] at hc
    exact (by
      calc
        _ = (ENNReal.ofReal ((3 : ℝ) ^ d / (4 * T)) * ENNReal.ofReal ((16 : ℝ) ^ d) *
            ENNReal.ofReal (2 * γ * lam)) * volume (eBall z r) := by ac_rfl
        _ ≤ _ := mul_le_mul_left hc _)
  have hH : volume {x ∈ eBall z r | ∃ t : ℝ, (l x : ℝ) < t ∧ t < r ∧
      4 * ENNReal.ofReal T < ballEnergy h x t} ≤ ENNReal.ofReal ((2 * Q)⁻¹) * volume (eBall z r) := by
    refine hvolH.trans ?_
    have hb' := homogeneous_witness_budget (show 0 < d by omega) hAstar₀ hε hlam hsmallBudget
    have hq : (8 * (5 : ℝ) ^ d * A ^ (2 * d)) = 2 * Q := by dsimp [Q]; ring
    change (3 : ℝ) ^ d / T * (6 / 5 : ℝ) ^ d * (Φ₂ * E) ^ 2 * 6 ^ d ≤ _ at hb'
    rw [hq] at hb'
    have hc := ENNReal.ofReal_le_ofReal hb'
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)] at hc
    exact mul_le_mul_left hc _
  calc
    _ ≤ ENNReal.ofReal ((2 * Q)⁻¹) * volume (eBall z r) +
        ENNReal.ofReal ((2 * Q)⁻¹) * volume (eBall z r) := add_le_add hW hH
    _ = _ := by rw [← add_mul, halve_budget hQ]

end IsotropicDrift.Foundations.GradientCore

end
