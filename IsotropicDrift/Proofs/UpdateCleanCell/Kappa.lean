/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Proofs.UpdateCleanCell.RealNumerics
import IsotropicDrift.Proofs.UpdateCleanCell.Scales

/-!
# The constant `κ'` of `t.constitutive`(b) is at most `r^{-0.22 τ}`

The paper, Section 11: with `l = h = r_{n-2}`, `H' = H = r_{n-1}`,
`λ_* = r^{-δ₁}`, `e_* = 14 ε_{n-2}` and `r = r_n`, the constant
`C_d^{n+1} (e_*^{1/2} + θ + (l/H')^{1/2})` of `t.constitutive`(b) is at most `κ = r^{-0.22 τ}`.
Here `r_{n-2} = rShifted n`, `r_{n-1} = rShifted (n+1)` and `r_n = p.S.r n`.
-/

public section

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

theorem rShifted_eq_rpow (p : ConstructionParams d) (i : ℕ) :
    p.rShifted i = (3 : ℝ) ^ ((p.S.mShifted i : ℕ) : ℝ) := by
  unfold ConstructionParams.rShifted
  exact (Real.rpow_natCast _ _).symm

theorem radius_eq_rpow (p : ConstructionParams d) (n : ℕ) :
    p.S.r n = (3 : ℝ) ^ ((p.S.mShifted (n + 2) : ℕ) : ℝ) := by
  unfold ScaleParameters.r ScaleParameters.m
  exact (Real.rpow_natCast _ _).symm

theorem epsLadder_two (p : ConstructionParams d) (n : ℕ) :
    p.epsLadder n 2 = 14 * (p.rShifted n ^ (-p.K.tau p.α) / 10 ^ 4) := by
  unfold ConstructionParams.epsLadder ConstructionParams.epsShifted
  simp [ConstructionParams.epsFactor]

/-- The bound `κ' ≤ r^{-0.22 τ}` of Section 11. -/
theorem kappa_le_of_scales (p : ConstructionParams d) (n : ℕ)
    (hdata : ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
      (p.S.mShifted (n + 2)))
    (hδ0 : 0 < p.K.delta1 p.α) (hδt : p.K.delta1 p.α ≤ p.K.tau p.α / 200)
    (hD : 3 * p.E.cDepth ^ (n + 1) ≤ (p.S.r n) ^ (0.01 * p.K.tau p.α))
    {uS : ℝ} (hu0 : 0 ≤ uS) (hu : uS ≤ 3 * (p.rShifted (n + 1)) ^ (1 - 1.75 * p.K.tau p.α)) :
    p.E.cDepth ^ (n + 1) *
      (Real.sqrt (p.epsLadder n 2) +
        (if uS = 0 then 0 else (p.S.r n ^ (-p.K.delta1 p.α)) ^ (-(1 / 2 : ℝ)) *
          ((1 + uS) / p.rShifted n) ^ (1 / 2 : ℝ)) +
        (p.rShifted n / p.rShifted (n + 1)) ^ (1 / 2 : ℝ)) ≤
      p.S.r n ^ (-(0.22 * p.K.tau p.α)) := by
  have hDpos : 0 ≤ p.E.cDepth ^ (n + 1) := pow_nonneg (by linarith only [p.E.one_le_cDepth]) _
  rw [radius_eq_rpow] at hD ⊢
  rw [epsLadder_two, rShifted_eq_rpow p n, rShifted_eq_rpow p (n + 1)]
  rw [rShifted_eq_rpow p (n + 1)] at hu
  have hθ : (if uS = 0 then 0 else (((3 : ℝ) ^ ((p.S.mShifted (n + 2) : ℕ) : ℝ)) ^
      (-p.K.delta1 p.α)) ^ (-(1 / 2 : ℝ)) *
        ((1 + uS) / (3 : ℝ) ^ ((p.S.mShifted n : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) ≤
      ((3 : ℝ) ^ ((p.S.mShifted (n + 2) : ℕ) : ℝ)) ^ (-(0.23 * p.K.tau p.α)) := by
    split_ifs
    · exact Real.rpow_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le _
    · refine theta_le hdata hδ0 hδt hu0 ?_
      exact hu
  exact kappa_le hdata hθ hDpos hD

end IsotropicDrift.UpdateCleanCell

end
