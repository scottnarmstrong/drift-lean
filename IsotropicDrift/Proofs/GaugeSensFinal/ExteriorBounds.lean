/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FluxPairing
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Proofs.GaugeSensFinal.NormCompare
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# The gradient bounds (S2) transported to localized fields

The paper, Section 12 (`(S2)`) and Section 12: the magnitude in (S2)
dominates the four fields `∇u`, `∇v`, `∇u + ∇v` and `c∇u - cᵗ∇v`, so each of them, localized
to a set that stays off the core `K`, has normalized `L^{4d}` norm at most the (S2) bound.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem vecEuclideanNorm_add_le_mixMag (c : Vec d → Mat d) {Q : Set (Vec d)} (u v : H1Function Q)
    (x : Vec d) : vecEuclideanNorm (u.grad x + v.grad x) ≤ mixMag c u v x := by
  unfold mixMag vecEuclideanNorm
  have h₁ := vecNormSq_nonneg (u.grad x)
  have h₂ := vecNormSq_nonneg (v.grad x)
  have h₄ := vecNormSq_nonneg (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x))
  exact Real.sqrt_le_sqrt (by linarith)

theorem vecEuclideanNorm_flux_le_mixMag (c : Vec d → Mat d) {Q : Set (Vec d)}
    (u v : H1Function Q) (x : Vec d) :
    vecEuclideanNorm (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)) ≤
      mixMag c u v x := by
  unfold mixMag vecEuclideanNorm
  have h₁ := vecNormSq_nonneg (u.grad x)
  have h₂ := vecNormSq_nonneg (v.grad x)
  have h₃ := vecNormSq_nonneg (u.grad x + v.grad x)
  exact Real.sqrt_le_sqrt (by linarith)

/-- The localized magnitude of an `L²` field is measurable for the normalized measure. -/
theorem aesm_avg_norm_indicator {Q S : Set (Vec d)} {X : Vec d → Vec d} (hX2 : VecMemLp 2 Q X)
    (hS : MeasurableSet S) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (S.indicator X x))
      ((volume Q)⁻¹ • volume.restrict Q) := by
  have := (GradMemLpOn.memLp_vecEuclideanNorm
    (show GradMemLpOn Q 2 X from hX2)).aestronglyMeasurable
  rw [vecEuclideanNorm_indicator]
  exact (this.indicator hS).mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)

/-- A field dominated by the (S2) magnitude, localized to a set off the core, inherits the
(S2) bound. -/
theorem avg_indicator_le_of_mixMag {Q K S : Set (Vec d)} {c : Vec d → Mat d}
    {u v : H1Function Q} {X : Vec d → Vec d} (hX2 : VecMemLp 2 Q X) (hS : MeasurableSet S)
    (hSE : ∀ᵐ x ∂volume.restrict Q, x ∈ S → x ∈ Q \ K)
    (hX : ∀ᵐ x ∂volume.restrict Q, vecEuclideanNorm (X x) ≤ mixMag c u v x) {Λ : ℝ}
    (h : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q ((Q \ K).indicator (mixMag c u v)) ≤
      ENNReal.ofReal Λ) :
    avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (fun x => vecEuclideanNorm (S.indicator X x)) ≤
      ENNReal.ofReal Λ := by
  refine le_trans ?_ h
  unfold avgLpNorm
  refine eLpNorm_mono_ae_real (aesm_avg_norm_indicator hX2 hS) ?_
  filter_upwards [Measure.ae_smul_measure hSE (volume Q)⁻¹,
    Measure.ae_smul_measure hX (volume Q)⁻¹] with x hxS hxX
  rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem (hxS hx)]
    exact hxX
  · rw [indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    by_cases hx' : x ∈ Q \ K
    · rw [indicator_of_mem hx']
      exact mixMag_nonneg _ _ _ _
    · rw [indicator_of_notMem hx']

end IsotropicDrift.Construction

end
