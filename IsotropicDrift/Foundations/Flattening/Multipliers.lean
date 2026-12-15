/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.L2Operator

/-!
# Pointwise L² multipliers and measurable restrictions

The operators are defined on equivalence classes. Their action on
representatives and on the inner product is explicit.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening

section General

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lifting a pointwise bounded family of linear maps to L². -/
theorem exists_pointwiseL2 (T : X → E →ₗ[ℝ] F) (K : ℝ)
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => T x (u x)) μ)
    (hb : ∀ᵐ x ∂μ, ∀ v, ‖T x v‖ ≤ K * ‖v‖) :
    ∃ A : Lp E 2 μ →L[ℝ] Lp F 2 μ,
      ∀ u : Lp E 2 μ, ⇑(A u) =ᵐ[μ] fun x => T x (u x) := by
  let S (u : Lp E 2 μ) := fun x => T x (u x)
  have hbound (u : Lp E 2 μ) : eLpNorm (S u) 2 μ ≤ ENNReal.ofReal K * ‖u‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm u) (hb.mono fun x hx => hx (u x)) _
  have hmem (u : Lp E 2 μ) : MemLp (S u) 2 μ :=
    (hbound u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
  have hsub (u v : Lp E 2 μ) : S (u - v) =ᵐ[μ] S u - S v := by
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [S, hx, Pi.sub_apply, map_sub]
  have hsmul (a : ℝ) (u : Lp E 2 μ) : S (a • u) =ᵐ[μ] a • S u := by
    filter_upwards [Lp.coeFn_smul a u] with x hx
    simp only [S, hx, Pi.smul_apply, map_smul]
  exact ⟨liftL2Operator S hmem hsub hsmul hbound,
    liftL2Operator_apply_ae S hmem hsub hsmul hbound⟩

/-- Multiplication of an L² field by a bounded scalar coefficient. -/
theorem exists_scaleL2 (a : X → ℝ) (ha : AEStronglyMeasurable a μ) (K : ℝ)
    (hb : ∀ᵐ x ∂μ, |a x| ≤ K) :
    ∃ A : Lp E 2 μ →L[ℝ] Lp E 2 μ,
      ∀ u : Lp E 2 μ, ⇑(A u) =ᵐ[μ] fun x => a x • u x := by
  let T (x : X) : E →ₗ[ℝ] E := a x • LinearMap.id
  exact exists_pointwiseL2 T K (fun u => ha.smul (Lp.aestronglyMeasurable u))
    (hb.mono fun x hx v => by
      change ‖a x • v‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication of a scalar L² function by a bounded field coefficient. -/
theorem exists_scaleToFieldL2 (a : X → F) (ha : AEStronglyMeasurable a μ) (K : ℝ)
    (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ K) :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp F 2 μ,
      ∀ u : Lp ℝ 2 μ, ⇑(A u) =ᵐ[μ] fun x => u x • a x := by
  let T (x : X) : ℝ →ₗ[ℝ] F := LinearMap.id.smulRight (a x)
  exact exists_pointwiseL2 T K (fun u => (Lp.aestronglyMeasurable u).smul ha)
    (hb.mono fun x hx v => by
      change ‖v • a x‖ ≤ _
      rw [norm_smul, mul_comm K]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))

variable (E) in
/-- The L² restriction operator, viewed as an orthogonal projection on the ambient space. -/
theorem exists_indicatorL2 {S : Set X} (hS : MeasurableSet S) :
    ∃ A : Lp E 2 μ →L[ℝ] Lp E 2 μ,
      ∀ u : Lp E 2 μ, ⇑(A u) =ᵐ[μ] S.indicator ⇑u := by
  obtain ⟨A, hA⟩ := exists_scaleL2 (E := E) (μ := μ) (S.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hS).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      by_cases hx : x ∈ S <;> simp [hx])
  exact ⟨A, fun u => (hA u).mono fun x hx => by
    rw [hx]
    by_cases hs : x ∈ S <;> simp [hs]⟩

omit [NormedSpace ℝ E] in
/-- The ambient norm of a truncated representative equals its restricted norm. -/
theorem norm_indicatorL2 {S : Set X} (hS : MeasurableSet S)
    {u v : Lp E 2 μ} (hv : ⇑v =ᵐ[μ] S.indicator ⇑u) :
    ‖v‖ = (eLpNorm ⇑u 2 (μ.restrict S)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae hv, eLpNorm_indicator_eq_eLpNorm_restrict hS]

omit [NormedSpace ℝ E] in
/-- A truncation can be moved from either side of an L² inner product to the other. -/
theorem inner_indicatorL2 [InnerProductSpace ℝ E] {S : Set X}
    {u u' v v' : Lp E 2 μ}
    (hu : ⇑u' =ᵐ[μ] S.indicator ⇑u) (hv : ⇑v' =ᵐ[μ] S.indicator ⇑v) :
    inner ℝ u' v = inner ℝ u v' := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, inner_zero_left, inner_zero_right]

omit [NormedSpace ℝ E] in
/-- The norm of a projection onto a measurable set is bounded by the ambient norm. -/
theorem norm_indicatorL2_le {S : Set X} (hS : MeasurableSet S) {u v : Lp E 2 μ}
    (hv : ⇑v =ᵐ[μ] S.indicator ⇑u) : ‖v‖ ≤ ‖u‖ := by
  rw [norm_indicatorL2 hS hv, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)


end General

end IsotropicDrift.Foundations.Flattening
