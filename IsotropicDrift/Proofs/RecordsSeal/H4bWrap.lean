/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `p.records`, step 10: the norm estimate behind (H4)(b) (Section 13)

If `f ≤ A g + R` a.e. on `U` for measurable `f, g ≥ 0`, then
`T ‖f‖_{L̲^p(U)} ≤ A (T ‖g‖_{L̲^p(U)}) + T R`: the underlined norm is the norm of the probability
measure `|U|⁻¹ 1_U dx`, Minkowski's inequality and the norm of a constant.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

theorem recordsSeal_avg_le {U : Set (PDE.Vec d)} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hp1 : 1 ≤ p)
    (hpos : 0 < volume U) (htop : volume U < ∞) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    {f g : PDE.Vec d → ℝ} (hfm : AEStronglyMeasurable f (volume.restrict U))
    (hle : ∀ᵐ x ∂(volume.restrict U), f x ≤ A * g x + R) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    avgLpNorm p U f ≤ ENNReal.ofReal A * avgLpNorm p U g + ENNReal.ofReal R := by
  have hprob : IsProbabilityMeasure ((volume U)⁻¹ • volume.restrict U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos htop
  set μ' : Measure (PDE.Vec d) := (volume U)⁻¹ • volume.restrict U with hμ'
  have hfm' : AEStronglyMeasurable f μ' := hfm.smul_measure _
  have hle' : ∀ᵐ x ∂μ', ‖f x‖ ≤ ‖A * g x + R‖ := by
    have := Measure.ae_smul_measure hle ((volume U)⁻¹)
    filter_upwards [this] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 x),
      abs_of_nonneg (add_nonneg (mul_nonneg hA (hg0 x)) hR)]
    exact hx
  unfold avgLpNorm
  calc eLpNorm f p μ' ≤ eLpNorm (fun x => A * g x + R) p μ' := eLpNorm_mono_ae hfm' hle'
    _ ≤ eLpNorm (fun x => A * g x) p μ' + eLpNorm (fun _ => R) p μ' :=
        eLpNorm_add_le hp1
    _ = ENNReal.ofReal A * eLpNorm g p μ' + ENNReal.ofReal R := by
        congr 1
        · have := eLpNorm_const_smul (μ := μ') (p := p) A g
          rw [show (fun x => A * g x) = A • g from rfl, this]
          simp [Real.enorm_eq_ofReal hA]
        · rw [eLpNorm_const' R hp0 hpt]
          simp [hprob.measure_univ, Real.enorm_eq_ofReal hR]

/-- **(H4)(b) from the pointwise bound** (Section 13): `T ‖f‖ ≤ A (T ‖g‖) + T R ≤ A G + T R ≤ E`. -/
theorem recordsSeal_H4b_assemble {U : Set (PDE.Vec d)} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hp1 : 1 ≤ p) (hpos : 0 < volume U) (htop : volume U < ∞) {A R T G E : ℝ} (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G) {f g : PDE.Vec d → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict U))
    (hle : ∀ᵐ x ∂(volume.restrict U), f x ≤ A * g x + R) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hg : ENNReal.ofReal T * avgLpNorm p U g ≤ ENNReal.ofReal G)
    (hnum : A * G + T * R ≤ E) : ENNReal.ofReal T * avgLpNorm p U f ≤ ENNReal.ofReal E := by
  have h1 := recordsSeal_avg_le hp0 hpt hp1 hpos htop hA hR hfm hle hf0 hg0
  calc ENNReal.ofReal T * avgLpNorm p U f
      ≤ ENNReal.ofReal T * (ENNReal.ofReal A * avgLpNorm p U g + ENNReal.ofReal R) :=
        mul_le_mul_right h1 _
    _ = ENNReal.ofReal A * (ENNReal.ofReal T * avgLpNorm p U g) + ENNReal.ofReal (T * R) := by
        rw [ENNReal.ofReal_mul hT]; ring
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal G + ENNReal.ofReal (T * R) := by gcongr
    _ = ENNReal.ofReal (A * G + T * R) := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (mul_nonneg hA hG) (mul_nonneg hT hR)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnum

end IsotropicDrift.Construction.RecordsSeal

end
