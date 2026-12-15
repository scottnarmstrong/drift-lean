/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Params.BaseRows
public import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Foundations.Params.Absorption

/-!
# The common base exponent

Appendix A chooses one threshold after all constants in the table.
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem uniform_and {P Q : ScaleParameters K α → ℕ → Prop}
    (hP : ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n, P S n)
    (hQ : ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n, Q S n) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n, P S n ∧ Q S n := by
  obtain ⟨M, HM⟩ := hP
  obtain ⟨N, HN⟩ := hQ
  exact ⟨max M N, fun S hm n =>
    ⟨HM S ((le_max_left _ _).trans hm) n, HN S ((le_max_right _ _).trans hm) n⟩⟩

/-- The three conditions in the contraction row of Appendix A. -/
theorem eventually_contraction_row (hd : 3 ≤ d) (hα : 1 < α)
    (C₁ Cfrac : ℝ) (hC₁ : 0 < C₁) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (20 ≤ S.bigL n ^ (1 / 4 : ℝ) ∧ S.eps 0 ≤ K.cEff / 8) ∧
      (let f := ∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))
       C₁ * (f ^ min (1 / 2 : ℝ) (2 / d) + Cfrac * f) ≤ 1 / 8) :=
  uniform_and K (eventually_contraction_scale K hα)
    (eventually_contraction_fraction K hd hα C₁ Cfrac hC₁)

/-- One threshold for all rows of Appendix A, as asserted in the paper. -/
theorem eventually_appendix_table (hd : 3 ≤ d) (hα : 1 < α)
    (gStar vStar Ccount C₁ Cfrac A' Cenergy Cd Cgauss Cr CL Cstage Cpow : ℝ)
    (hg : 0 < gStar) (hv : 0 < vStar) (hC₁ : 0 < C₁) (hCenergy : 0 < Cenergy)
    (hCd : 1 ≤ Cd) {sR sL sDepth sStage sPow : ℝ}
    (hsR : 0 < sR) (hsL : 0 < sL) (hsDepth : 0 < sDepth)
    (hsStage : 0 < sStage) (hsPow : 0 < sPow) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) ∧ 60 ≤ S.bigL n) ∧
      (2 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4) ∧
        S.eps (n + 1) = S.bigL n ^ (-K.tau α) * S.eps n ∧ S.eps (n + 1) ≤ S.eps n / 4) ∧
      (S.r 0 ^ (-(K.tau α / 4)) ≤ (10 : ℝ) ^ (-100 : ℝ) * K.rSep ^ (-2 : ℝ) ∧
        2 * cRad d * Construction.cAttach d * S.r 0 ^ (-(K.tau α / 4)) ≤ gStar ∧
        (∑' j : ℕ, S.r j ^ (-(K.tau α / 16))) ≤ 1 / 10 ^ 3 ∧
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ vStar) ∧
      (Ccount * (20 + (S.capN (n + 12) : ℝ)) ≤ S.r n ^ (K.tau α / 100)) ∧
      ((20 ≤ S.bigL n ^ (1 / 4 : ℝ) ∧ S.eps 0 ≤ K.cEff / 8) ∧
        (let f := ∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))
         C₁ * (f ^ min (1 / 2 : ℝ) (2 / d) + Cfrac * f) ≤ 1 / 8)) ∧
      (let s := fun ν : ℕ => S.r n * (3 : ℝ) ^ (ν * (S.m (n + 1) - S.m n) / nSub d)
       3000 ≤ S.bigL n ^ (1 / (nSub d : ℝ)) ∧
         ∀ ν : ℕ, 1000 ≤ s (ν + 1) / s ν ∧ (∑ μ ∈ Finset.range ν, s (μ + 1)) ≤ 1.1 * s ν) ∧
      (288 ≤ S.bigL n ^ (0.45 - 1.7 * K.tau α)) ∧
      (6 * K.rSep ≤ S.r n ^ (0.01 * K.tau α) ∧
        400 * Construction.cAttach d ≤ S.r n ^ (0.05 * K.tau α)) ∧
      (4 ≤ S.r 0 ^ (K.delta1 α / 100) ∧
        (2 : ℝ) ^ (K.upsilon α + 1) ≤ S.r 0 ^ ((K.upsilon α : ℝ) * K.delta1 α / 100)) ∧
      (64 * (67 : ℝ) ^ d * A' * (1 + 2 / K.tau α) /
        ((K.upsilon α : ℝ) * K.delta1 α) ≤ Real.log (S.r 0)) ∧
      (3 * (d : ℝ) * (S.m (n + 1) : ℝ) ^ 3 ≤ S.r n ^ K.delta1 α) ∧
      (Cenergy * Cd ^ (n + 2) * (S.capN (n + 8) : ℝ) ^ Cenergy * Real.log (S.r n) ≤
        S.r n ^ (K.tau α / 100)) ∧
      (262 * Real.sqrt d * (S.capN (n + 8) : ℝ) * S.r n + 3 * (66 * Real.sqrt d * S.r n) <
        S.r (n + 1) / 100) ∧
      (Cgauss * (2 : ℝ) ^ K.upsilon α * S.r n ^ (1.33 * (d : ℝ)) * Real.exp (-(S.m n : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * S.r n ^ (-7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ∧
      (6 * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 * (5 * S.r 0) ^ d *
        Real.exp (-2 * ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-(S.m 0 : ℝ) ^ 2)) ∧
      (Cr ≤ S.r n ^ sR) ∧ (CL ≤ S.bigL n ^ sL) ∧ (Cd ^ (n + 1) ≤ S.r n ^ sDepth) ∧
      ((2 : ℝ) ^ (Cstage * ((n : ℝ) + 10) ^ 2) ≤ S.r n ^ sStage) ∧
      ((S.m n : ℝ) ^ Cpow ≤ S.r n ^ sPow) :=
  uniform_and K (eventually_sixty_le_bigL K hα) <|
  uniform_and K (eventually_eps_quarter K hα) <|
  uniform_and K (eventually_generation_thresholds K hd hα hg hv) <|
  uniform_and K (eventually_count_cap K hα Ccount) <|
  uniform_and K (eventually_contraction_row K hd hα C₁ Cfrac hC₁) <|
  uniform_and K (eventually_substep_scales K hd hα) <|
  uniform_and K (eventually_update_scale K hα) <|
  uniform_and K (eventually_attachment_scale K hα) <|
  uniform_and K (eventually_upsilon_power K hd hα) <|
  uniform_and K (eventually_mark_log K A') <|
  uniform_and K (eventually_probability_cubic K hd hα) <|
  uniform_and K (eventually_energy_prefactor K hα Cenergy Cd hCenergy hCd) <|
  uniform_and K (eventually_record_reach K hα) <|
  uniform_and K (eventually_separation_gaussian K hd hα Cgauss) <|
  uniform_and K (eventually_stagezero_exponential K hd) <|
  uniform_and K (eventually_const_le_r_rpow K hα Cr hsR) <|
  uniform_and K (eventually_const_le_bigL_rpow K hα CL hsL) <|
  uniform_and K (eventually_stage_pow_le_r_rpow K hα Cd hsDepth) <|
  uniform_and K (eventually_two_rpow_stage_le_r_rpow K hα Cstage hsStage) <|
  eventually_m_rpow_le_r_rpow K hα Cpow hsPow

end IsotropicDrift.ScaleParameters

end
