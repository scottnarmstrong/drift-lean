/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Sobolev.ClassicalGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Measure.LpPower

/-!
# The cutoff gradient lives in the fourfold cover

The paper, Section 15. A function bounded by `γ` on the
union `B⁴` of the balls `B_{4ρ}(x_i)` (`k` of them) and vanishing off it has `L²`-norm at most
`C γ k^{1/2} ρ^{d/2}`. The cutoff gradient vanishes where the cutoff equals one.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletDrift

variable {d : ℕ}

/-- The cutoff has zero gradient where it attains its maximum value one. -/
theorem classicalGradient_eq_zero_of_eq_one {ψ : Vec d → ℝ} (hψ : ∀ x, ψ x ≤ 1) {x : Vec d}
    (hx : ψ x = 1) : classicalGradient ψ x = 0 := by
  have hmax : IsLocalMax ψ x := Filter.Eventually.of_forall fun y => by rw [hx]; exact hψ y
  have h := IsLocalMax.fderiv_eq_zero hmax
  funext i
  simp [classicalGradient, h]

/-- The volume of the fourfold cover is at most `k` times the volume of one ball. -/
theorem volume_cover_le (centers : Finset (Vec d)) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (⋃ o ∈ centers, eBall o (4 * ρ))).toReal ≤
      centers.card * ((volume (eBall (0 : Vec d) 1)).toReal * (4 * ρ) ^ d) := by
  have hb : ∀ o ∈ centers, volume (eBall o (4 * ρ)) =
      ENNReal.ofReal ((4 * ρ) ^ d) * volume (eBall (0 : Vec d) 1) := fun o _ => by
    simpa using volume_eBall_scale (0 : Vec d) o (s := 1) (t := 4 * ρ) one_pos (by positivity)
  have hfin : volume (eBall (0 : Vec d) 1) ≠ ⊤ := volume_eBall_ne_top _ _
  have h1 : volume (⋃ o ∈ centers, eBall o (4 * ρ)) ≤
      ∑ o ∈ centers, volume (eBall o (4 * ρ)) := measure_biUnion_finset_le _ _
  rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul] at h1
  have hne : (centers.card : ℝ≥0∞) * (ENNReal.ofReal ((4 * ρ) ^ d) * volume (eBall (0 : Vec d) 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  have h2 := ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast] at h2
  calc _ ≤ _ := h2
    _ = (centers.card : ℝ) * ((volume (eBall (0 : Vec d) 1)).toReal * (4 * ρ) ^ d) := by ring

/-- `L²`-norm of a function bounded by `γ` on the cover and zero off it. -/
theorem eLpNorm_cover_le (centers : Finset (Vec d)) {ρ : ℝ} (hρ : 0 < ρ) {U : Set (Vec d)}
    {f : Vec d → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hf : AEStronglyMeasurable f (volume.restrict U))
    (hout : ∀ᵐ x ∂volume.restrict U, x ∉ (⋃ o ∈ centers, eBall o (4 * ρ)) → f x = 0)
    (hin : ∀ᵐ x ∂volume.restrict U, x ∈ (⋃ o ∈ centers, eBall o (4 * ρ)) → |f x| ≤ γ) :
    (eLpNorm f 2 (volume.restrict U)).toReal ≤
      γ * Real.sqrt (centers.card * ((volume (eBall (0 : Vec d) 1)).toReal * (4 * ρ) ^ d)) := by
  set S := ⋃ o ∈ centers, eBall o (4 * ρ) with hSdef
  have hSo : IsOpen S := isOpen_biUnion fun o _ => HarnackCore.isOpen_eBall o (by positivity)
  have hSm : MeasurableSet S := hSo.measurableSet
  have hdom : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ ‖S.indicator (fun _ => γ) x‖ := by
    filter_upwards [hout, hin] with x h1 h2
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hγ]
      exact h2 hx
    · rw [h1 hx, norm_zero]
      exact norm_nonneg _
  have h1 := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hf hdom
  rw [eLpNorm_indicator_const hSm.nullMeasurableSet (by norm_num) (by simp)] at h1
  have hvfin : volume S ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun o _ => volume_eBall_ne_top o (4 * ρ))
    (measure_biUnion_finset_le _ _)
  have hμfin : (volume.restrict U) S ≠ ⊤ :=
    ne_top_of_le_ne_top hvfin (Measure.restrict_le_self S)
  have hfin : ‖γ‖ₑ * ((volume.restrict U) S) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top enorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμfin)
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hγ]
    at h2
  rw [ENNReal.toReal_ofNat] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hγ)
  rw [Real.sqrt_eq_rpow, one_div]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by norm_num)
  exact (ENNReal.toReal_mono hvfin (Measure.restrict_le_self S)).trans (volume_cover_le centers hρ)

/-- The cover constant, written with `ρ^{d/2}`. -/
theorem sqrt_cover_eq (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (k * ((volume (eBall (0 : Vec d) 1)).toReal * (4 * ρ) ^ d)) =
      Real.sqrt k * (Real.sqrt ((volume (eBall (0 : Vec d) 1)).toReal * 4 ^ d) *
        ρ ^ ((d : ℝ) / 2)) := by
  have h1 : (k : ℝ) * ((volume (eBall (0 : Vec d) 1)).toReal * (4 * ρ) ^ d) =
      k * (((volume (eBall (0 : Vec d) 1)).toReal * 4 ^ d) * ρ ^ d) := by
    rw [mul_pow]; ring
  have h2 : Real.sqrt (ρ ^ d) = ρ ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [h1, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity), h2]

end IsotropicDrift.Foundations.DirichletDrift
