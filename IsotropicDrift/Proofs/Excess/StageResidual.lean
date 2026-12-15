/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Excess.ResidualCover
import IsotropicDrift.Proofs.Excess.ResidualNorm
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic

/-! # The stage-`n` residual on the next-stage cube -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem bigL_eq_odd (p : ConstructionParams d) (n : ℕ) :
    ∃ q : ℕ, p.S.bigL n = ((2 * q + 1 : ℕ) : ℝ) := by
  let k := p.S.m (n + 1) - p.S.m n
  have hm : p.S.m n ≤ p.S.m (n + 1) := by
    simp only [ScaleParameters.m, mShifted_eq_exponent]
    exact (Scales.exponent_strictMono (p.K.tau_pos p.S.one_lt_alpha)
      p.S.one_le_mBase).monotone (by omega)
  have he : p.S.bigL n = (3 : ℝ) ^ k := by
    unfold ScaleParameters.bigL ScaleParameters.r k
    rw [pow_sub₀ (3 : ℝ) (by norm_num) hm]
    rfl
  obtain ⟨q, hq⟩ : Odd ((3 : ℕ) ^ k) := (show Odd (3 : ℕ) by decide).pow
  exact ⟨q, he.trans (by exact_mod_cast hq)⟩

/-- At stage (n), (H4)(b) bounds the residual on each good tile; the other tiles miss (D).
Summing (d)-th powers on the (L_n^d) tiles gives the bound in Section 12. -/
theorem stage_residual_next_side {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n : ℕ} (hInd : InductionHypothesis p kit P X run n)
    (hd : 0 < d) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (y : Fin d → ℤ) {D : Set (Vec d)}
    (hD : D ⊆ cube (latticePoint y) (p.S.r (n + 1)))
    (hPm : MeasurableSet (pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending))
    (hDpm : Disjoint D (pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending))
    (hDgood : ∀ v : Fin d → ℤ, (D ∩ cube (latticePoint v) (p.S.r n)).Nonempty →
      good p kit run n v ω)
    (hmeas : AEStronglyMeasurable
      (fun x => vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) volume) :
    eLpNorm (fun x => vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) (d : ℕ)
        (volume.restrict D) ≤ ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ))) := by
  let r := p.S.r n
  let f := fun x => vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)
  let B := ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)))
  obtain ⟨q, hq⟩ := bigL_eq_odd p n
  let ι := Fin d → Fin (2 * q + 1)
  let v : ι → Fin d → ℤ := DriftLimit.tileCenter y (p.S.m n) q
  let U : ι → Set (Vec d) := fun j => D ∩ cube (latticePoint (v j)) r
  have hr : 0 < r := by unfold r ScaleParameters.r; positivity
  have hqr : ((2 * q + 1 : ℕ) : ℝ) * r = p.S.r (n + 1) := by
    rw [← hq, ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne']
  have hcover : D ≤ᵐ[volume] ⋃ j, U j := by
    have h := DriftLimit.cube_ae_le_tiles y (p.S.m n) q
    change cube (latticePoint y) (((2 * q + 1 : ℕ) : ℝ) * r) ≤ᵐ[volume]
      ⋃ j : ι, cube (latticePoint (v j)) r at h
    rw [hqr] at h
    filter_upwards [h] with x hx hxD
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hx (hD hxD))
    exact mem_iUnion.mpr ⟨j, hxD, hj⟩
  have hbound (j : ι) : eLpNorm f (d : ℕ) (volume.restrict (U j)) ≤ B := by
    by_cases hne : (U j).Nonempty
    · have hgood := hDgood (v j) hne
      have h := (hInd.h4 ω hω (v j) hgood).2.2 (latticePoint (v j))
        (DriftLimit.cube_subset_cube _ (by linarith only [hr]))
      apply le_trans (residual_eLpNorm_le_of_avgLpNorm hd hr hPm ?_ _) h
      intro x hx
      exact ⟨hx.2, fun hp => (Set.disjoint_left.mp hDpm) hx.1 hp⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, eLpNorm_measure_zero]
      exact zero_le
  have hcost := eLpNorm_dim_le_of_finite_cover hd hmeas hcover hbound
  have hcard : Fintype.card ι = (2 * q + 1) ^ d := by
    dsimp [ι]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hcard, Nat.cast_pow, ← ENNReal.rpow_natCast_mul, mul_inv_cancel₀ hd',
    ENNReal.rpow_one] at hcost
  have hL : 0 < p.S.bigL n := by rw [hq]; positivity
  have hcast : ((2 * q + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (p.S.bigL n) := by
    rw [hq, ENNReal.ofReal_natCast]
  rw [hcast, show B = ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) from rfl,
    ← ENNReal.ofReal_mul hL.le] at hcost
  have heq : p.S.bigL n * (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) =
      p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) := by
    rw [mul_left_comm]
    congr 1
    nth_rw 1 [← Real.rpow_one (p.S.bigL n)]
    rw [← Real.rpow_add hL]
    norm_num
  rwa [heq] at hcost

end IsotropicDrift.Construction

end
