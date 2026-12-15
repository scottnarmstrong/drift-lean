/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.CurrentDuality
public import IsotropicDrift.Foundations.Flattening.OperatorEstimates

/-!
# Localized norm estimate for the flattened current

Test the adjoint pairing with the current restricted to the testing set.
The gradient pairing only sees the input off the cores, and the normalized
value pairing puts the full radius weight on the forcing.
-/

public section

open Filter MeasureTheory Set PDE InnerProductSpace
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

private theorem inner_weighted_value
    {b n f F : ScalarLp Ω 2} (hb : ⇑b =ᵐ[volumeOn Ω] fun x => A.radiusWeight x * n x)
    (hF : ⇑F =ᵐ[volumeOn Ω] fun x => A.radiusWeight x * f x) :
    inner ℝ f b = inner ℝ F n := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb, hF] with x hx hy
  rw [hx, hy, RCLike.inner_apply', RCLike.inner_apply', conj_trivial, conj_trivial]
  ring

/-- Estimate on any measurable set that contains each sampling ball it meets. -/
theorem current_local_norm_le
    {G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2}
    {B N : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2}
    (hG : ∀ Y, ⇑(G Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.gradientOperator fun x => (Y x).toVec))
    (hB : ∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.valueOperator fun x => (Y x).toVec)
    (hNB : ∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] fun x => A.radiusWeight x * N Y x)
    (hN : ∀ Y, ⇑(N Y) =ᵐ[volumeOn Ω] fun x => B Y x / A.radiusWeight x)
    {C : ℝ} (hC : 0 ≤ C)
    (hGn : ∀ Y, ‖G Y‖ ≤ C * ‖Y‖) (hNn : ∀ Y, ‖N Y‖ ≤ C * ‖Y‖)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) (hball : A.ContainsMeetingBalls E) :
    (eLpNorm ⇑(currentLinearMap G B (q, f)) 2 (volumeOn E)).toReal ≤ C *
      ((eLpNorm ⇑q 2 (volumeOn (E \ A.coreUnion))).toReal +
        (eLpNorm (fun x => A.radiusWeight x * f x) 2 (volumeOn E)).toReal) := by
  let Q := currentLinearMap G B (q, f)
  let E₀ := E \ A.coreUnion
  have hE₀ : MeasurableSet E₀ := hE.diff A.coreUnion_measurable
  obtain ⟨I, hI⟩ := exists_indicatorL2 (μ := volumeOn Ω) (HilbertVec d) hE
  obtain ⟨J, hJ⟩ := exists_indicatorL2 (μ := volumeOn Ω) (HilbertVec d) hE₀
  obtain ⟨Iₛ, hIₛ⟩ := exists_indicatorL2 (μ := volumeOn Ω) ℝ hE
  obtain ⟨W, hW⟩ := exists_scaleL2 (E := ℝ) (μ := volumeOn Ω) A.radiusWeight
    A.radiusWeight_continuous.aestronglyMeasurable (∑ i, A.radius i)
    (ae_of_all _ A.abs_radiusWeight_le)
  let Y := I Q
  have hY : VanishesOff (volumeOn Ω) E ⇑Y := vanishesOff_indicator (hI Q)
  have hY' : VanishesOff (volumeOn Ω) E (fun x => (Y x).toVec) := by
    filter_upwards [hY] with x hx he
    rw [hx he]
    rfl
  have hraw := A.operators_vanishOff hball hY'
  have hGoff : VanishesOff (volumeOn Ω) E₀ ⇑(G Y) := by
    filter_upwards [hG Y, hraw.1,
      ae_restrict_of_ae (A.ae_gradientOperator_eq_zero_on_cores fun x => (Y x).toVec)]
      with x hx hg hcore hout
    have hz : A.gradientOperator (fun y => (Y y).toVec) x = 0 := by
      by_cases hK : x ∈ A.coreUnion
      · exact hcore hK
      · exact hg fun he => hout ⟨he, hK⟩
    rw [hx, toHilbertVecField, hz, ← Internal.toHilbert_apply, map_zero]
  have hNoff : VanishesOff (volumeOn Ω) E ⇑(N Y) := by
    filter_upwards [hN Y, hB Y, hraw.2] with x hn hb hz hx
    rw [hn, hb, hz hx, zero_div]
  have hpair : inner ℝ Q Y = inner ℝ (J q) (G Y) - inner ℝ (Iₛ (W f)) (N Y) := by
    rw [currentLinearMap_pairing, inner_eq_inner_indicator_of_vanishesOff (hJ q) hGoff,
      A.inner_weighted_value (hNB Y) (hW f),
      inner_eq_inner_indicator_of_vanishesOff (hIₛ (W f)) hNoff]
  have hself : inner ℝ Q Y = ‖Y‖ ^ 2 := by
    rw [inner_eq_inner_indicator_of_vanishesOff (hI Q) hY, real_inner_self_eq_norm_sq]
  have hpairle : ‖Y‖ ^ 2 ≤ C * (‖J q‖ + ‖Iₛ (W f)‖) * ‖Y‖ := by
    rw [← hself, hpair]
    calc
      _ ≤ ‖J q‖ * ‖G Y‖ + ‖Iₛ (W f)‖ * ‖N Y‖ :=
        sub_le_iff_le_add.mpr (by
          have h := add_le_add (real_inner_le_norm (J q) (G Y))
            (neg_le_of_abs_le (abs_real_inner_le_norm (Iₛ (W f)) (N Y)))
          linarith only [h])
      _ ≤ ‖J q‖ * (C * ‖Y‖) + ‖Iₛ (W f)‖ * (C * ‖Y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hGn Y) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hNn Y) (norm_nonneg _))
      _ = _ := by ring
  have hnorm : ‖Y‖ ≤ C * (‖J q‖ + ‖Iₛ (W f)‖) := by
    by_cases hz : ‖Y‖ = 0
    · rw [hz]
      exact mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [pow_two] at hpairle
      exact le_of_mul_le_mul_right hpairle (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hEY : ‖Y‖ = (eLpNorm ⇑Q 2 (volumeOn E)).toReal := by
    rw [norm_indicatorL2 hE (hI Q), show (volumeOn Ω).restrict E = volumeOn E from
      Measure.restrict_restrict_of_subset hEΩ]
  have hEq : ‖J q‖ = (eLpNorm ⇑q 2 (volumeOn E₀)).toReal := by
    rw [norm_indicatorL2 hE₀ (hJ q), show (volumeOn Ω).restrict E₀ = volumeOn E₀ from
      Measure.restrict_restrict_of_subset (sdiff_subset.trans hEΩ)]
  have hEf : ‖Iₛ (W f)‖ = (eLpNorm (fun x => A.radiusWeight x * f x) 2 (volumeOn E)).toReal := by
    rw [norm_indicatorL2 hE (hIₛ (W f)), eLpNorm_congr_ae
      (ae_mono Measure.restrict_le_self (hW f)), show (volumeOn Ω).restrict E = volumeOn E from
      Measure.restrict_restrict_of_subset hEΩ]
    rfl
  rwa [hEY, hEq, hEf] at hnorm

end IsotropicDrift.Foundations.Flattening.SamplingFamily
