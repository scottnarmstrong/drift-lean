/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import PDEFoundation.Measure.BallVolume

/-!
# The `L²` bound of a test pair (Section 11)

A test pair has `‖F‖_{L²(U)} ≤ C' 𝖭`, `𝖭 = S^{1-d/2}`, `U = B_{6S}(z₀)`: from
`|F| ≤ C S^{1-d}` on `U` and `|U| = |B₁| (6S)^d`; the constant is `C' = (6^d |B₁|)^{1/2} C`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem testPair_eBall_eq_euclideanBall {c : Vec d} {r : ℝ} (hr : 0 < r) :
    eBall c r = euclideanBall c r := by
  ext y
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

/-- **`‖F‖_{L²(U)} ≤ C 𝖭`** (Section 11): `(∫_U |F|²)^{1/2} ≤ c_d C S^{1-d/2}` with
`c_d = (6^d |B₁|)^{1/2}`. -/
theorem testPair_L2_bound (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (p : ConstructionParams d) (st : State d) (σ S C : ℝ)
      (z₀ : Fin d → ℤ) (tp : TestPair p st σ S C z₀), 0 < S →
      Real.sqrt (∫ x in eBall (latticePoint z₀) (6 * S), vecEuclideanNorm (tp.F x) ^ 2) ≤
        c * C * S ^ (1 - (d : ℝ) / 2) := by
  let ω : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt ((6 : ℝ) ^ d * ω), Real.sqrt_nonneg _, ?_⟩
  intro p st σ S C z₀ tp hS
  obtain ⟨K₁, K₂, K₃, h1, h2, h3, hF, -, -, hsum⟩ := tp.bound
  have hSr : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS.le _
  have hK : K₁ ≤ C * S ^ (1 - (d : ℝ)) := by
    have := mul_nonneg hSr h2
    have := mul_nonneg hS.le h3
    linarith only [hsum, ‹0 ≤ S ^ (1 / 2 : ℝ) * K₂›, ‹0 ≤ S * K₃›]
  let U := eBall (latticePoint z₀) (6 * S)
  have hR : 0 < 6 * S := by positivity
  have hUm : MeasurableSet U := (testPair_isOpen_eBall _ _).measurableSet
  have hvol : (volume U).toReal = (6 * S) ^ d * ω := by
    change (volume (eBall (latticePoint z₀) (6 * S))).toReal = _
    rw [testPair_eBall_eq_euclideanBall hR]
    exact volume_euclideanBall_toReal_eq_unit_mul_of_pos _ hR
  have : IsFiniteMeasure (volume.restrict U) := testPair_finite_restrict_eBall _ _
  have hint : (∫ x in U, vecEuclideanNorm (tp.F x) ^ 2) ≤ K₁ ^ 2 * (volume U).toReal := by
    calc (∫ x in U, vecEuclideanNorm (tp.F x) ^ 2) ≤ ∫ _ in U, K₁ ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (integrable_const _) ?_
          refine (ae_restrict_iff' hUm).mpr (Filter.Eventually.of_forall fun x hx => ?_)
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hF x hx) 2
      _ = K₁ ^ 2 * (volume U).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          rfl
  have hvol0 : 0 ≤ (6 * S) ^ d * ω := by positivity
  calc Real.sqrt (∫ x in U, vecEuclideanNorm (tp.F x) ^ 2)
      ≤ Real.sqrt (K₁ ^ 2 * (volume U).toReal) := Real.sqrt_le_sqrt hint
    _ = K₁ * Real.sqrt ((6 * S) ^ d * ω) := by
        rw [hvol, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]
    _ ≤ C * S ^ (1 - (d : ℝ)) * Real.sqrt ((6 * S) ^ d * ω) :=
        mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)
    _ = Real.sqrt ((6 : ℝ) ^ d * ω) * C * S ^ (1 - (d : ℝ) / 2) := by
        have e1 : (6 * S) ^ d * ω = (S ^ (d / 2 : ℝ)) ^ 2 * ((6 : ℝ) ^ d * ω) := by
          rw [← Real.rpow_natCast (S ^ (d / 2 : ℝ)) 2, ← Real.rpow_mul hS.le, mul_pow]
          have : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) := by push_cast; ring
          rw [this, Real.rpow_natCast]
          ring
        have e2 : S ^ (1 - (d : ℝ)) * S ^ (d / 2 : ℝ) = S ^ (1 - (d : ℝ) / 2) := by
          rw [← Real.rpow_add hS]
          congr 1
          ring
        rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hS.le _), ← e2]
        ring

end IsotropicDrift.Construction

end
