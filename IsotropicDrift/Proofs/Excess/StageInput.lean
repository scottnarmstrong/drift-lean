/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic

/-! # The stage-`n` excess on the two smaller cubes -/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem rShifted_le_r (p : ConstructionParams d) {i n : ℕ} (h : i ≤ n + 2) :
    p.rShifted i ≤ p.S.r n := by
  unfold ConstructionParams.rShifted ScaleParameters.r ScaleParameters.m
  rw [mShifted_eq_exponent, mShifted_eq_exponent]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
  exact (Scales.exponent_strictMono (p.K.tau_pos p.S.one_lt_alpha)
    (show 0 < p.S.mBase from p.S.one_le_mBase)).monotone h

/-- Apply (H4)(a) at the cube centre, as in Section 12. The two dates are indexed by
`k = 1, 2` at stage `n + 1` and by `k - 1` at stage `n`. -/
theorem previous_side_excess_of_good {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n k : ℕ} (hInd : InductionHypothesis p kit P X run n)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    {y : Fin d → ℤ} (hy : good p kit run n y ω)
    (hcontinue : k = 1 ∨ Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (continuingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending
        (((n + 1 : ℕ) : ℤ) - k))) :
    ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.rShifted (n + 3 - k))))
      (run.sigma n) (p.epsLadder n (k - 1)) := by
  have hidx : n + 2 - (k - 1) = n + 3 - k := by omega
  have hdate : (n : ℤ) - ((k - 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - k := by omega
  have hr : 0 ≤ p.S.r n := by unfold ScaleParameters.r; positivity
  have hsub : cube (latticePoint y) (p.rShifted (n + 2 - (k - 1))) ⊆
      cube (latticePoint y) (4 * p.S.r n) :=
    DriftLimit.cube_subset_cube _ ((rShifted_le_r p (Nat.sub_le ..)).trans
      (by linarith only [hr]))
  have hcont : k - 1 = 0 ∨ Disjoint (cube (latticePoint y) (p.rShifted (n + 2 - (k - 1))))
      (continuingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending
        ((n : ℤ) - ((k - 1 : ℕ) : ℤ))) := by
    rw [hidx, hdate]
    exact hcontinue.imp (fun h => by omega) id
  have he := (hInd.h4 ω hω y hy).2.1 (k - 1) (by omega) y hsub hcont
  rwa [hidx] at he

end IsotropicDrift.Construction

end
