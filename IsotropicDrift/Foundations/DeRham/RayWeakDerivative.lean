/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayValueLimit
public import IsotropicDrift.Foundations.DeRham.TruncatedWeakPairing
public import IsotropicDrift.Foundations.DeRham.TestDuality
import IsotropicDrift.Foundations.DeRham.RayPairing
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Weak derivatives of the full supported ray operator

For the homotopy in the skew-potential construction (Section 4 of an earlier version), uniform estimates for the finite derivatives pass to the integration
by parts functional. The scalar Lp dual representation gives the
derivative for arbitrary compactly supported Lp source data.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Distributions

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem test_memLp {d : ℕ} (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (q : ℝ≥0∞)
    (μ : Measure (Vec d)) (hμ : μ ≤ volume) : MemLp φ q μ :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (μ := volume)).mono_measure hμ

private noncomputable def testToLp {d : ℕ} (q : ℝ≥0∞) (μ : Measure (Vec d)) (hμ : μ ≤ volume) :
    𝓓((⊤ : Opens (Vec d)), ℝ) →ₗ[ℝ] Lp ℝ q μ where
  toFun φ := (test_memLp φ q μ hμ).toLp φ
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(test_memLp (φ + ψ) q μ hμ).coeFn_toLp,
      (test_memLp φ q μ hμ).coeFn_toLp, (test_memLp ψ q μ hμ).coeFn_toLp,
      Lp.coeFn_add ((test_memLp φ q μ hμ).toLp φ) ((test_memLp ψ q μ hμ).toLp ψ)] with x h hφ hψ ha
    rw [h, ha, Pi.add_apply, hφ, hψ]
    rfl
  map_smul' t φ := by
    apply Lp.ext
    filter_upwards [(test_memLp (t • φ) q μ hμ).coeFn_toLp, (test_memLp φ q μ hμ).coeFn_toLp,
      Lp.coeFn_smul t ((test_memLp φ q μ hμ).toLp φ)] with x h hφ hs
    rw [RingHom.id_apply, h, hs, Pi.smul_apply, hφ]
    rfl

private theorem integrable_rayComponent_mul_testDerivative {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hf : Integrable f) (hfm : Measurable f) (hfc : HasCompactSupport f)
    (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (i k : Fin d) :
    Integrable (fun x => rayComponent θ f i x * fderiv ℝ (φ : Vec d → ℝ) x (basisVec k)) := by
  let q := fun x => fderiv ℝ (φ : Vec d → ℝ) x (basisVec k)
  have hφ : ContDiff ℝ 1 (φ : Vec d → ℝ) := φ.contDiff.of_le (by simp)
  have hq : Continuous q := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨B, hB⟩ := hq.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv_apply ℝ (basisVec k))
  exact (integrable_rayKernel_pair_and_integral_eq hd (hθ.integrable_of_hasCompactSupport hθc)
    hf hθ.measurable hfm hq.measurable hθc hfc ((norm_nonneg _).trans (hB 0)) hB i).2.1

private noncomputable def derivativeFunctional {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hf : Integrable f) (hfm : Measurable f) (hfc : HasCompactSupport f) (i k : Fin d) :
    𝓓((⊤ : Opens (Vec d)), ℝ) →ₗ[ℝ] ℝ where
  toFun φ := -(∫ x, rayComponent θ f i x * fderiv ℝ (φ : Vec d → ℝ) x (basisVec k))
  map_add' φ ψ := by
    have hdφ := (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 (φ : Vec d → ℝ)).differentiable one_ne_zero
    have hdψ := (ψ.contDiff.of_le (by simp) : ContDiff ℝ 1 (ψ : Vec d → ℝ)).differentiable one_ne_zero
    have he (x : Vec d) : rayComponent θ f i x * fderiv ℝ (⇑(φ + ψ)) x (basisVec k) =
        rayComponent θ f i x * fderiv ℝ (⇑φ) x (basisVec k) +
        rayComponent θ f i x * fderiv ℝ (⇑ψ) x (basisVec k) := by
      change rayComponent θ f i x * fderiv ℝ ((⇑φ) + (⇑ψ)) x (basisVec k) = _
      rw [fderiv_add (hdφ x) (hdψ x), add_apply, mul_add]
    simp_rw [he, integral_add
      (integrable_rayComponent_mul_testDerivative hd hθ hθc hf hfm hfc φ i k)
      (integrable_rayComponent_mul_testDerivative hd hθ hθc hf hfm hfc ψ i k), neg_add]
  map_smul' t φ := by
    have hdφ := (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 (φ : Vec d → ℝ)).differentiable one_ne_zero
    have he (x : Vec d) : rayComponent θ f i x * fderiv ℝ (⇑(t • φ)) x (basisVec k) =
        t * (rayComponent θ f i x * fderiv ℝ (⇑φ) x (basisVec k)) := by
      change rayComponent θ f i x * fderiv ℝ (t • (⇑φ)) x (basisVec k) = _
      rw [fderiv_const_smul (hdφ x) t, smul_apply, smul_eq_mul, mul_left_comm]
    simp_rw [he, integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_neg]

/-- A scalar averaged ray has an entrywise weak derivative for every
finite (p ge 2). The derivative bound depends only on the chosen density,
enclosing ball, exponent and the two coordinate directions. -/
theorem exists_weakDerivative_rayComponent {d : ℕ} (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hθB : tsupport θ ⊆ euclideanBall c R)
    {p : ℝ} (hp : 2 ≤ p) (i k : Fin d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Vec d → ℝ}, Measurable f → Integrable f →
      MemLp f (ENNReal.ofReal p) volume → HasCompactSupport f →
      tsupport f ⊆ euclideanBall c R →
        ∃ D : Vec d → ℝ, MemLp D (ENNReal.ofReal p) volume ∧
          eLpNorm D (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume ∧
          ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ x, rayComponent θ f i x * fderiv ℝ φ x (basisVec k)) = -∫ x, D x * φ x := by
  let U := euclideanBall c R
  let μ := (volume : Measure (Vec d)).restrict U
  have hUm : MeasurableSet U := measurableSet_euclideanBall _ _
  let : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  have hp₁ : 1 < p := by linarith
  let p' := ENNReal.ofReal p
  let q' := ENNReal.ofReal (p / (p - 1))
  have hpq := Real.HolderConjugate.conjExponent hp₁
  let : Fact (1 ≤ p') := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁.le⟩
  let : Fact (1 ≤ q') := ⟨by simpa only [q', Real.conjExponent, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  let : p'.HolderConjugate q' := hpq.ennrealOfReal
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_eLpNorm_fderiv_truncatedRayComponent_le hd
    hθ hθc hR hθB hp i k
  refine ⟨C, hC, ?_⟩
  intro f hfm hf hfp hfc hfB
  let K := tsupport f
  let A := C * eLpNorm f p' volume
  have hA : A < ⊤ := ENNReal.mul_lt_top hC hfp.eLpNorm_lt_top
  have hf₀ (x : Vec d) (hx : x ∉ K) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hfs : Function.support f ⊆ U := (subset_tsupport _).trans hfB
  let j := testToLp q' μ Measure.restrict_le_self
  let T := derivativeFunctional hd hθ.continuous hθc hf hfm hfc i k
  have hT (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) : ‖T φ‖ ≤ A.toReal * ‖j φ‖ := by
    have hφ₁ : ContDiff ℝ 1 (φ : Vec d → ℝ) := φ.contDiff.of_le (by simp)
    let qφ := fun x => fderiv ℝ (φ : Vec d → ℝ) x (basisVec k)
    have hqφ : Continuous qφ := (hφ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨B, hB⟩ := hqφ.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv_apply ℝ (basisVec k))
    obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
    have hl := tendsto_integral_truncatedRayComponent_mul hd hθ.continuous hf hfm hfc.isCompact
      hf₀ hR ((norm_nonneg _).trans (hM 0)) ((subset_tsupport _).trans hθB)
      (fun x => by simpa only [Real.norm_eq_abs] using hM x) hfs hqφ.measurable
      ((norm_nonneg _).trans (hB 0)) hB i
    have hn (n : ℕ) : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hb (n : ℕ) := hCbound hfm hf hfp hfc.isCompact hf₀ hfs (hn n)
    have hL (n : ℕ) : ‖∫ x, truncatedRayComponent θ f K (n + 1) i x * qφ x‖ ≤
        A.toReal * ‖j φ‖ := by
      have hh := norm_integral_truncatedRayComponent_mul_fderiv_le hθ₁ hθc hf hφ₁
        φ.hasCompactSupport hfc.isCompact hf₀ hθB hfB (p := p') (q := q') i k ((hb n).trans_lt hA)
      exact hh.trans (by
        change _ ≤ A.toReal * ‖(test_memLp φ q' μ Measure.restrict_le_self).toLp φ‖
        rw [Lp.norm_toLp]
        exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hA.ne (hb n)) ENNReal.toReal_nonneg)
    have hl' := le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hl) (Eventually.of_forall hL)
    change ‖-(∫ x, rayComponent θ f i x * qφ x)‖ ≤ _
    rw [norm_neg]
    exact hl'
  obtain ⟨g, hg, hrepr⟩ := exists_scalarLp_density_of_test_bound hp₁ j T ENNReal.toReal_nonneg hT
  refine ⟨U.indicator g, (memLp_indicator_iff_restrict hUm).2 (Lp.memLp g), ?_, ?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hUm]
    have hge := (Lp.memLp g).eLpNorm_lt_top
    have hle := ENNReal.ofReal_le_ofReal hg
    rw [Lp.norm_def, ENNReal.ofReal_toReal hge.ne, ENNReal.ofReal_toReal hA.ne] at hle
    exact hle
  · intro φ hφ hφc
    let φT : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    have he : (∫ x, g x * j φT x ∂μ) = ∫ x, U.indicator g x * φ x := by
      have hI : (fun x => U.indicator g x * φ x) = U.indicator (fun x => g x * φ x) :=
        funext fun x => (indicator_mul_left (i := x) U (⇑g) φ).symm
      rw [hI, integral_indicator hUm]
      apply integral_congr_ae
      filter_upwards [(test_memLp φT q' μ Measure.restrict_le_self).coeFn_toLp] with x hx
      change (test_memLp φT q' μ Measure.restrict_le_self).toLp φT x = φ x at hx
      change g x * (test_memLp φT q' μ Measure.restrict_le_self).toLp φT x = g x * φ x
      rw [hx]
    have hr := (hrepr φT).trans he
    change -(∫ x, rayComponent θ f i x * fderiv ℝ φ x (basisVec k)) =
      ∫ x, U.indicator g x * φ x at hr
    exact neg_eq_iff_eq_neg.mp hr

end IsotropicDrift.Foundations.DeRham
