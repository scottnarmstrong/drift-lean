/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Proofs.Harnack.EquationScale
import PDEFoundation.Measure.AffineNormalizedVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaling the drift budgets and logarithmic enclosure

The normalized norms in Section 4 are unchanged by
pullback of the domain. Multiplying the drift by the observation radius
accounts for the corresponding factor in the right-hand side.
-/

public section

open PDE Set MeasureTheory Matrix
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Truncation

variable {d : ℕ}

/-- A normalized norm under dilation has only the scalar amplitude factor. -/
theorem harnack_avgLpNorm_dilate {s N : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    {p : ℝ≥0∞} {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (s • U)))
    (hbound : avgLpNorm p (s • U) f ≤ ENNReal.ofReal N) :
    avgLpNorm p U (fun x => s * f (s • x)) ≤ ENNReal.ofReal (s * N) := by
  let μ := normalizedVolumeOn U
  have he : (fun x => s * f (s • x)) = s • (f ∘ (fun x : Vec d => s • x)) := rfl
  change eLpNorm (fun x => s * f (s • x)) p μ ≤ _
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal hs.le, ENNReal.ofReal_mul hs.le]
  have h := eLpNorm_comp_measurePreserving (p := p) (hf.smul_measure (volume (s • U))⁻¹)
    (measurePreserving_smul_normalizedVolumeOn_smul_set hs U)
  rw [h]
  exact mul_le_mul_right hbound _

/-- The weighted drift magnitude is positively homogeneous, including when
the quadratic form has value zero. -/
theorem harnack_fluxMagnitude_smul {s : ℝ} (hs : 0 < s) (a : Mat d) (v : Vec d) :
    fluxMagnitude a (s • v) = s * fluxMagnitude a v := by
  let A := (symmPart a)⁻¹
  change Real.sqrt ((s • v) ⬝ᵥ (A *ᵥ (s • v))) = s * Real.sqrt (v ⬝ᵥ (A *ᵥ v))
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]

/-- Pulling an indicator back commutes with the drift amplitude. -/
theorem harnack_dilate_indicator {s : ℝ} (A : Set (Vec d)) (f : Vec d → ℝ) :
    (fun x => s * A.indicator f (s • x)) =
      ((fun x : Vec d => s • x) ⁻¹' A).indicator (fun x => s * f (s • x)) := by
  funext x
  by_cases hx : s • x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ _ from hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ _ from hx), mul_zero]

/-- Restoring physical coordinates translates both endpoints of the
logarithmic enclosure by the same amount. -/
theorem harnack_log_interval_restore {s C : ℝ} (hs : 0 < s) {h : Vec d → ℝ}
    (hpos : ∀ᵐ x ∂volume.restrict (eBall (0 : Vec d) (s / 2)), 0 < h x)
    (hunit : ∃ lo hi : ℝ, hi - lo ≤ C ∧
      ∀ᵐ x ∂volume.restrict (eBall (0 : Vec d) (1 / 2)),
        lo ≤ Real.log (s⁻¹ * h (s • x)) ∧ Real.log (s⁻¹ * h (s • x)) ≤ hi) :
    ∃ lo hi : ℝ, hi - lo ≤ C ∧
      ∀ᵐ x ∂volume.restrict (eBall (0 : Vec d) (s / 2)),
        lo ≤ Real.log (h x) ∧ Real.log (h x) ≤ hi := by
  obtain ⟨lo, hi, hlen, hvals⟩ := hunit
  refine ⟨lo + Real.log s, hi + Real.log s, by rwa [add_sub_add_right_eq_sub], ?_⟩
  have he : s⁻¹ • eBall (0 : Vec d) (s / 2) = eBall 0 (1 / 2) := by
    rw [smul_eBall_zero d (inv_pos.mpr hs)]
    congr 1
    field_simp
  have h := harnack_ae_dilate (inv_pos.mpr hs) (U := eBall (0 : Vec d) (s / 2)) (he ▸ hvals)
  filter_upwards [h, hpos] with x hx hxp
  rw [smul_inv_smul₀ hs.ne', Real.log_mul (inv_ne_zero hs.ne') hxp.ne', Real.log_inv] at hx
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

end IsotropicDrift.Construction

end
