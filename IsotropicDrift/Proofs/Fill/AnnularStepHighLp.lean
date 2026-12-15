/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularL2Step
import IsotropicDrift.Proofs.Fill.AnnularHighLp
import IsotropicDrift.Proofs.Fill.FieldNorm

/-!
# Higher-exponent bound for a local field fill

The radius factor in the annular potential estimate cancels the inverse
radius from the cutoff gradient.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- An unanchored step, on the very same representative formula as the
square-integrable step, is bounded uniformly at every finite exponent
at least two. -/
theorem annularFillL2Step_high_norm (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      let A := roundAnnulus z (r * a) (r * b)
      let t := ENNReal.ofReal p
      ∀ (U : Set (Vec d)), A ⊆ U → volume U ≠ ⊤ →
      ∀ (ξ : Vec d → ℝ), Measurable ξ → (∀ x, ξ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ K / r) →
      (∀ x ∉ A, classicalGradient ξ x = 0) →
      ∀ (Y : Vec d → Vec d), VecMemLp t U Y →
        let V := annularFillL2Step hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) ξ none Y
        VecMemLp t U V ∧ vecLpNorm t U V ≤ ENNReal.ofReal C * vecLpNorm t U Y := by
  obtain ⟨C₀, hC₀, hcost⟩ := annularFluxPotential_high_bound hd ha hab hp
  have ht : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  refine ⟨1 + K * C₀, le_add_of_nonneg_right (mul_nonneg hK hC₀), ?_⟩
  intro z r hr A t U hAU hfin ξ hξ hRange hgrad hoff Y hY
  dsimp only
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let P := annularNegativePotentialL2 hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) Y
  have hμ := Measure.restrict_mono_set volume hAU
  have hYA : GradMemLpOn A t Y := fun i => (hY i).mono_measure hμ
  have hY2 : GradMemLpOn A 2 Y := fun i => ((hY i).mono_exponent ht).mono_measure hμ
  have hP : MemLp P t (volumeOn A) ∧
      eLpNorm P t (volumeOn A) ≤ ENNReal.ofReal (C₀ * r) * vecLpNorm t A Y := by
    have h := hcost z hr hY2 hYA
    dsimp only [P, annularNegativePotentialL2]
    rw [dite_eq_left hY2]
    refine ⟨h.1.neg, ?_⟩
    change eLpNorm (-(annularFluxPotential hd z _ _ hY2).toFun) t _ ≤ _
    rw [eLpNorm_neg]
    exact h.2
  change VecMemLp t U (fillFieldStep ξ P Y) ∧ _
  obtain ⟨hm, hn⟩ := fillFieldStep_norm ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans ht)
    (isOpen_roundAnnulus ..).measurableSet hAU hξ hRange (div_nonneg hK hr.le) hgrad hoff hP.1 hY
  refine ⟨hm, hn.trans ?_⟩
  have hmono : vecLpNorm t A Y ≤ vecLpNorm t U Y := eLpNorm_mono_measure _ hμ
  have hfactor : ENNReal.ofReal (K / r) * ENNReal.ofReal (C₀ * r) = ENNReal.ofReal (K * C₀) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hK hr.le)]
    congr 1
    field_simp
  calc
    _ ≤ vecLpNorm t U Y +
        ENNReal.ofReal (K / r) * (ENNReal.ofReal (C₀ * r) * vecLpNorm t A Y) :=
      add_le_add le_rfl (mul_le_mul_right hP.2 _)
    _ = vecLpNorm t U Y + ENNReal.ofReal (K * C₀) * vecLpNorm t A Y := by
      rw [← mul_assoc, hfactor]
    _ ≤ vecLpNorm t U Y + ENNReal.ofReal (K * C₀) * vecLpNorm t U Y :=
      add_le_add le_rfl (mul_le_mul_right hmono _)
    _ = _ := by
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hK hC₀), ENNReal.ofReal_one, add_mul, one_mul]

end IsotropicDrift.Construction

end
