/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelCancellation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiation of the finite source-point ray integral

For (e.homotopy) in the skew-potential construction, the bounded ray-time integrals can be
differentiated directly. The derivative contains the cancelled profile from
`KernelCancellation`, plus an extra displacement factor.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The finite ray operator for one displacement component and one scalar
current component. The density is evaluated in source-point coordinates. -/
@[expose] noncomputable def truncatedRayComponent {d : ℕ}
    (θ f : Vec d → ℝ) (K : Set (Vec d)) (V : ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  ∫ p : ℝ × Vec d, p.1 * (1 + p.1) ^ (d - 2) * θ (x + p.1 • (x - p.2)) *
    (x i - p.2 i) * f p.2 ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K))

private theorem hasFDerivAt_weighted_integral_of_continuous_on_compact
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {μ : Measure A} {K : Set A} (hK : IsCompact K)
    (hμ : ∀ᵐ a ∂μ, a ∈ K) {w : A → ℝ} (hw : Integrable w μ)
    {F : X → A → ℝ} {D : X → A → (X →L[ℝ] ℝ)}
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hFD : ∀ x a, HasFDerivAt (F · a) (D x a) x) (x₀ : X) :
    HasFDerivAt (fun x => ∫ a, w a • F x a ∂μ) (∫ a, w a • D x₀ a ∂μ) x₀ ∧
      Integrable (fun a => w a • D x₀ a) μ := by
  have hB : IsCompact (Metric.closedBall x₀ 1 ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨N, hN⟩ := hB.exists_bound_of_continuousOn hF.continuousOn
  have hx : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hFa (x : X) : AEStronglyMeasurable (fun a => w a • F x a) μ :=
    hw.aestronglyMeasurable.smul (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (fun a => w a • D x₀ a) μ :=
    hw.aestronglyMeasurable.smul (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hFi : Integrable (fun a => w a • F x₀ a) μ :=
    (hw.norm.mul_const N).mono' (hFa x₀) (hμ.mono fun a ha => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hN (x₀, a) ⟨hx, ha⟩) (norm_nonneg _))
  have hDb : ∀ᵐ a ∂μ, ∀ x ∈ Metric.closedBall x₀ 1, ‖w a • D x a‖ ≤ ‖w a‖ * M :=
    hμ.mono fun a ha x hx => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (x, a) ⟨hx, ha⟩) (norm_nonneg _)
  have hDi : Integrable (fun a => w a • D x₀ a) μ :=
    (hw.norm.mul_const M).mono' hDa (hDb.mono fun _ h => h _ hx)
  refine ⟨?_, hDi⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall hFa) hFi hDa hDb (hw.norm.mul_const M)
    (ae_of_all _ fun a x _ => (hFD x a).const_smul (w a))

private theorem contDiff_ray_value_joint {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (i : Fin d) :
    ContDiff ℝ 1 (fun w : Vec d × (ℝ × Vec d) =>
      w.2.1 * (1 + w.2.1) ^ (d - 2) * θ (w.1 + w.2.1 • (w.1 - w.2.2)) *
        (w.1 i - w.2.2 i)) := by
  fun_prop

/-- A finite truncated ray is differentiable for any integrable source. -/
theorem differentiableAt_truncatedRayComponent_and_fderiv_eq {d : ℕ} {θ f : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hf : Integrable f)
    {K : Set (Vec d)} (hK : IsCompact K) {V : ℝ} (i : Fin d) (x : Vec d) :
    DifferentiableAt ℝ (truncatedRayComponent θ f K V i) x ∧ ∀ k : Fin d,
    fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k) =
      ∫ p : ℝ × Vec d, p.1 * (1 + p.1) ^ (d - 2) *
        (displacementDerivativeProfile θ x (x + p.1 • (x - p.2)) i k +
          (x i - p.2 i) * fderiv ℝ θ (x + p.1 • (x - p.2)) (basisVec k)) * f p.2
        ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K)) := by
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 V)).prod
    ((volume : Measure (Vec d)).restrict K)
  let F : Vec d → (ℝ × Vec d) → ℝ := fun x p =>
    p.1 * (1 + p.1) ^ (d - 2) * θ (x + p.1 • (x - p.2)) * (x i - p.2 i)
  let D : Vec d → (ℝ × Vec d) → (Vec d →L[ℝ] ℝ) := fun x p => fderiv ℝ (F · p) x
  let : IsFiniteMeasure ((volume : Measure (Vec d)).restrict K) :=
    ⟨by simp only [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hcompact : IsCompact (Icc (0 : ℝ) V ×ˢ K) := isCompact_Icc.prod hK
  have hs : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) V ×ˢ K :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hK.isClosed.measurableSet)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hp =>
        (ae_restrict_mem hK.isClosed.measurableSet).mono fun _ hz => ⟨Ioc_subset_Icc_self hp, hz⟩)
  have hF : ContDiff ℝ 1 (Function.uncurry F) := contDiff_ray_value_joint hθ i
  have hFD (x : Vec d) (p : ℝ × Vec d) : HasFDerivAt (F · p) (D x p) x := by
    have hp : ContDiff ℝ 1 (fun x : Vec d => (x, p)) := contDiff_id.prodMk contDiff_const
    exact ((hF.comp hp).differentiable one_ne_zero x).hasFDerivAt
  have hDformula (x : Vec d) (p : ℝ × Vec d) :
      D x p = (fderiv ℝ (Function.uncurry F) (x, p)).comp
        (ContinuousLinearMap.inl ℝ (Vec d) (ℝ × Vec d)) := by
    have hp : HasFDerivAt (fun x => (x, p))
        (ContinuousLinearMap.inl ℝ (Vec d) (ℝ × Vec d)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (x := x) (c := p))
    exact ((hF.differentiable one_ne_zero _).hasFDerivAt.comp x hp).fderiv
  have hDc : Continuous (Function.uncurry D) := by
    have hcont := hF.continuous_fderiv one_ne_zero
    have he : Function.uncurry D = fun q => (fderiv ℝ (Function.uncurry F) q).comp
        (ContinuousLinearMap.inl ℝ (Vec d) (ℝ × Vec d)) := by
      funext q
      exact hDformula q.1 q.2
    rw [he]
    exact hcont.clm_comp continuous_const
  have hw : Integrable (fun p : ℝ × Vec d => f p.2) μ := by
    simpa only [one_mul] using (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) V)) (1 : ℝ)).mul_prod
      (hf.integrableOn (s := K))
  obtain ⟨hder, hint⟩ := hasFDerivAt_weighted_integral_of_continuous_on_compact hcompact hs hw
    hF.continuous hDc hFD x
  have he : (fun w => ∫ p : ℝ × Vec d, f p.2 • F w p ∂μ) =
      truncatedRayComponent θ f K V i := by
    funext w
    simp only [truncatedRayComponent, F, smul_eq_mul]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  rw [he] at hder
  refine ⟨hder.differentiableAt, fun k => ?_⟩
  rw [hder.fderiv, ContinuousLinearMap.integral_apply hint]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [D, F, smul_apply, smul_eq_mul,
      fderiv_ray_integrand_eq (hθ.differentiable one_ne_zero)]
    ring

/-- The observed-coordinate derivative under the finite ray integrals. -/
theorem fderiv_truncatedRayComponent_eq {d : ℕ} {θ f : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hf : Integrable f)
    {K : Set (Vec d)} (hK : IsCompact K) {V : ℝ} (i k : Fin d) (x : Vec d) :
    fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k) =
      ∫ p : ℝ × Vec d, p.1 * (1 + p.1) ^ (d - 2) *
        (displacementDerivativeProfile θ x (x + p.1 • (x - p.2)) i k +
          (x i - p.2 i) * fderiv ℝ θ (x + p.1 • (x - p.2)) (basisVec k)) * f p.2
        ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K)) :=
  (differentiableAt_truncatedRayComponent_and_fderiv_eq hθ hf hK i x).2 k

end IsotropicDrift.Foundations.DeRham
