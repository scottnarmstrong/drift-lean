/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.UpdateOverlapDual.Exponents
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The substep ratio is large (Section 11)

`l_ν = s_{ν+1}/s_ν ≥ L^{1/n_sub}/3` and `L^{1/n_sub} = 3^{(m_{n+1} - m_n)/n_sub}` with
`m_{n+1} - m_n ≥ (τ/2) m_n`; for a large base exponent `l_ν ≥ 3^d ≥ 27`.  In particular
`7 s_ν ≤ s_{ν+1}`, which places the cubes of side `s_ν` covering `B_{3 s_ν}(x_W)` in
`B_{6 s_{ν+1}}(z) + [-S/2, S/2]^d` (Section 11).
-/

public section

open Real

namespace IsotropicDrift.UpdateCompareB

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateOverlapDual

variable {d : ℕ}

/-- `3^d ≤ l_ν` at large base scale, hence `7 s_ν ≤ s_{ν+1}`. -/
theorem cmpb_ratio_scale (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (3 : ℝ) ^ d ≤ substepRatio p n ν ∧ 7 * substepScale p n ν ≤ substepScale p n (ν + 1) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have ht := hierarchy_tau_pos (K := K) hα
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨⌈20 * d * (d + 1) / K.tau α⌉₊, fun T hT E η Λ n ν => ?_⟩
  intro p
  have hM : 20 * (d : ℝ) * (d + 1) / K.tau α ≤ (T.m n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hT.trans (overlapDual_mBase_le T n))
  rw [div_le_iff₀ ht] at hM
  set M : ℝ := (T.m n : ℝ) with hMdef
  set τ : ℝ := K.tau α with hτ
  have hns : (nSub d : ℝ) = 10 * d := by unfold nSub; push_cast; ring
  have hns0 : (0 : ℝ) < nSub d := by rw [hns]; linarith
  have hΔlo : τ / 2 * M ≤ (T.m (n + 1) : ℝ) - M := by
    have := overlapDual_m_step_ge T n; linarith only [this]
  set Δ : ℝ := (T.m (n + 1) : ℝ) - M with hΔ
  have hl := trialCap_substepRatio_bounds (by omega : 0 < d) p n ν
  rw [overlapDual_bigL_rpow] at hl
  have h1 : (3 : ℝ) ^ ((d : ℝ) + 1) ≤ (3 : ℝ) ^ (Δ / nSub d) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ hns0, hns]
    nlinarith only [hΔlo, hM]
  have h2 : (3 : ℝ) ^ ((d : ℝ) + 1) = 3 ^ d * 3 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
  have h4 : (3 : ℝ) ^ d ≤ substepRatio p n ν := by
    have := hl.1
    rw [div_le_iff₀ (by norm_num)] at this
    linarith only [this, h1, h2]
  refine ⟨h4, ?_⟩
  have h27 : (7 : ℝ) ≤ 3 ^ d := by
    calc (7 : ℝ) ≤ 3 ^ 3 := by norm_num
      _ ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hs0 : 0 < substepScale p n ν := by
    unfold substepScale ScaleParameters.r
    positivity
  have hS : substepScale p n (ν + 1) = substepRatio p n ν * substepScale p n ν := by
    unfold substepRatio
    field_simp
  rw [hS]
  nlinarith only [h27, h4, hs0]

end IsotropicDrift.UpdateCompareB

end
