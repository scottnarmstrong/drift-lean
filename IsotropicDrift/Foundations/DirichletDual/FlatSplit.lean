/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.RetainedCover
public import PDEFoundation.Measure.BallVolume

/-!
# Splitting an `L²` norm over good pieces and a small exceptional set

The paper, Section 15 (the flattening step).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

/-- An `L²` norm splits into the norm on a set `E` plus a sup bound on the rest of a set `B`
off which the function vanishes. -/
theorem eLpNorm_two_le_add_of_support {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {E B : Set X} (hE : MeasurableSet E) (hB : MeasurableSet B)
    (h0 : ∀ᵐ x ∂μ, x ∉ E → x ∉ B → f x = 0) {c : ℝ}
    (hbd : ∀ᵐ x ∂μ.restrict (B \ E), |f x| ≤ c) :
    eLpNorm f 2 μ ≤ eLpNorm f 2 (μ.restrict E) + ENNReal.ofReal c * μ B ^ (1 / 2 : ℝ) := by
  have hsplit : f =ᵐ[μ] E.indicator f + (B \ E).indicator f := by
    filter_upwards [h0] with x hx
    by_cases hxE : x ∈ E
    · simp [hxE]
    · by_cases hxB : x ∈ B
      · simp [hxE, hxB]
      · simp [hx hxE hxB, hxE, hxB]
  have hBE : MeasurableSet (B \ E) := hB.diff hE
  have h1 : eLpNorm (E.indicator f) 2 μ = eLpNorm f 2 (μ.restrict E) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hE
  have h2 : eLpNorm ((B \ E).indicator f) 2 μ ≤ ENNReal.ofReal c * μ B ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBE]
    have h := eLpNorm_le_of_ae_bound (p := 2) (μ := μ.restrict (B \ E)) (f := f)
      (hf.mono_measure Measure.restrict_le_self) (hbd.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
    rw [Measure.restrict_apply_univ] at h
    have e : ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / 2 := by norm_num
    rw [e, mul_comm] at h
    exact h.trans (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (measure_mono sdiff_subset) (by norm_num)))
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [h1]
  exact add_le_add le_rfl h2

/-- The Euclidean volume of the `2ρ`-enlarged exceptional cover: its square root is
`C(d) · √k · ρ^{d/2}`. -/
theorem exists_sqrt_volume_enlarged_cover_le (d : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (centers : Finset (Vec d)) {ρ : ℝ}, 0 < ρ →
      volume (⋃ c ∈ centers, eBall c (2 * ρ)) ≠ ⊤ ∧
      Real.sqrt (volume (⋃ c ∈ centers, eBall c (2 * ρ))).toReal ≤
        Cb * Real.sqrt centers.card * ρ ^ ((d : ℝ) / 2) := by
  let ω : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt (2 ^ d * ω), Real.sqrt_nonneg _, ?_⟩
  intro centers ρ hρ
  have hρ2 : 0 < 2 * ρ := by positivity
  have hfin : volume (euclideanBall (0 : Vec d) 1) ≠ ⊤ := volume_euclideanBall_ne_top _ (by norm_num)
  have hball : eBall (0 : Vec d) (2 * ρ) = euclideanBall (0 : Vec d) (2 * ρ) := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hρ2).symm
  have hv := volume_enlarged_cover_le centers hρ
  rw [hball, volume_euclideanBall_eq_unit_mul_of_pos _ hρ2] at hv
  have hfin' : (centers.card : ℝ≥0∞) * (ENNReal.ofReal ((2 * ρ) ^ d) *
      volume (euclideanBall (0 : Vec d) 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  have hfinU : volume (⋃ c ∈ centers, eBall c (2 * ρ)) ≠ ⊤ := ne_top_of_le_ne_top hfin' hv
  refine ⟨hfinU, ?_⟩
  have ht := ENNReal.toReal_mono hfin' hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast] at ht
  have hsq : Real.sqrt ((centers.card : ℝ) * ((2 * ρ) ^ d * ω)) =
      Real.sqrt (2 ^ d * ω) * Real.sqrt centers.card * ρ ^ ((d : ℝ) / 2) := by
    have hρd : Real.sqrt (ρ ^ d) = ρ ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      congr 1
      ring
    calc Real.sqrt ((centers.card : ℝ) * ((2 * ρ) ^ d * ω))
        = Real.sqrt ((2 ^ d * ω) * centers.card * ρ ^ d) := by
          congr 1
          rw [mul_pow]
          ring
      _ = Real.sqrt (2 ^ d * ω) * Real.sqrt centers.card * Real.sqrt (ρ ^ d) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = _ := by rw [hρd]
  rw [← hsq]
  exact Real.sqrt_le_sqrt ht

end IsotropicDrift.Foundations.DirichletDual
