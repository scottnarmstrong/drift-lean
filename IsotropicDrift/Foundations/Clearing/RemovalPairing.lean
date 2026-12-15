/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import IsotropicDrift.Foundations.Poincare.CurrentRepair
import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceDensity
import PDEFoundation.Sobolev.H1.GraphPairing

/-! # The ambient pairing used in the clearing recursion -/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare DeRham

variable {d : ℕ}

private noncomputable abbrev testH1 (φ : WeakTestFunction (univ : Set (Vec d))) : H1Function (univ : Set (Vec d)) :=
  (W1pFunction.ofContDiff isOpen_univ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2).toH1Function

private theorem scalarPairing_eq_inner {f : Vec d → ℝ} (hf : MemL2On (univ : Set (Vec d)) f)
    (v : H1Function (univ : Set (Vec d))) :
    (∫ x in (univ : Set (Vec d)), f x * v x) = inner ℝ (hf.toLp f) v.toW1pFunction.toW1pGraph.1.1 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, v.toW1pFunction.coeFn_toW1pGraph_fst] with x hx hv
  simp only [hx, hv, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- The distributional identity in Section 8 gives the same
identity against all ambient energy tests, once the supported data belong to
`L²`. This lets the cutoff product rule use the library H¹ formulation. -/
theorem hasNegativeDivergenceOnH1_univ_of_has_divergence
    {f : Vec d → ℝ} {J : Vec d → Vec d}
    (hf : MemL2On (univ : Set (Vec d)) f) (hJ : GradMemLpOn (univ : Set (Vec d)) 2 J)
    (hD : has_divergence J (-f)) :
    HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J f := by
  intro u
  let G : H1Graph (univ : Set (Vec d)) → ℝ := fun z => inner ℝ hJ.toHilbertVectorLp (h1GradientCLM z)
  let F : H1Graph (univ : Set (Vec d)) → ℝ := fun z => inner ℝ (hf.toLp f) z.1.1
  have hG : Continuous G := continuous_const.inner h1GradientCLM.continuous
  have hF : Continuous F := continuous_const.inner (continuous_subtype_val.fst)
  have hleft (v : H1Function (univ : Set (Vec d))) :
      (∫ x in (univ : Set (Vec d)), vecDot (J x) (v.grad x)) = G v.toW1pFunction.toW1pGraph :=
    setIntegral_vecDot_eq_inner_of_ae_eq _ _ _ _ hJ.coeFn_toHilbertVectorLp
      v.toW1pFunction.coeFn_toW1pGraph_snd
  have hright (v : H1Function (univ : Set (Vec d))) :
      (∫ x in (univ : Set (Vec d)), f x * v x) = F v.toW1pFunction.toW1pGraph :=
    scalarPairing_eq_inner hf v
  obtain ⟨approx⟩ := W1pFunction.hasSupportedSmoothApproximation_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u.toW1pFunction
  let φ (n : ℕ) := approx.toWeakTestFunction n
  have hT := H1Function.SupportedSmoothApproximation.tendsto_toH1Graph
    (u := u) isOpen_univ approx
  change Tendsto (fun n => (testH1 (φ n)).toW1pFunction.toW1pGraph) atTop
    (𝓝 u.toW1pFunction.toW1pGraph) at hT
  have hEq (n : ℕ) : G (testH1 (φ n)).toW1pFunction.toW1pGraph =
      F (testH1 (φ n)).toW1pFunction.toW1pGraph := by
    rw [← hleft, ← hright]
    have h := hD (φ n)
    simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] at h
    change (∫ x in univ, ∑ i, J x i * (φ n).partialDeriv i x) =
      ∫ x in univ, f x * (φ n).toFun x
    simpa only [setIntegral_univ] using h
  rw [hleft, hright]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hG.tendsto _).comp hT) ((hF.tendsto _).comp hT) (Eventually.of_forall hEq)

/-- Return from the whole-space energy pairing to compactly supported
smooth tests, as used at every stage of Section 8. -/
theorem has_divergence_of_hasNegativeDivergenceOnH1_univ {f : Vec d → ℝ} {J : Vec d → Vec d}
    (hD : HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J f) : has_divergence J (-f) := by
  intro φ
  have h := hD (testH1 φ)
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg]
  change (∫ x in univ, ∑ i, J x i * φ.partialDeriv i x) =
    ∫ x in univ, f x * φ.toFun x at h
  simpa only [setIntegral_univ] using h

/-- The scalar defect tests to zero on any measurable set that contains
its support, as in Section 8. -/
theorem meanZeroOn_cutoffSource_univ {W : Set (Vec d)} {ζ f : Vec d → ℝ}
    {J : Vec d → Vec d} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hf : MemL2On (univ : Set (Vec d)) f) (hJ : GradMemLpOn (univ : Set (Vec d)) 2 J)
    (hD : HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J f)
    (hsupp : Function.support (cutoffSource ζ f J) ⊆ W) :
    MeanZeroOn W (cutoffSource ζ f J) := by
  let φ : WeakTestFunction (univ : Set (Vec d)) := ⟨ζ, hζ, hζc, subset_univ _⟩
  let v := testH1 φ
  have h₁ : Integrable (fun x => ζ x * f x) := by
    have he := integrableOn_mul_of_memL2On v.memL2 hf
    change IntegrableOn (fun x => ζ x * f x) univ at he
    simpa only [IntegrableOn, Measure.restrict_univ] using he
  have h₂ : Integrable (fun x => vecDot (J x) (classicalGradient ζ x)) := by
    have he := integrableOn_vecDot_of_memVectorL2On hJ v.gradMemL2
    change IntegrableOn (fun x => vecDot (J x) (classicalGradient ζ x)) univ at he
    simpa only [IntegrableOn, Measure.restrict_univ] using he
  have h := hD v
  change (∫ x in univ, vecDot (J x) (classicalGradient ζ x)) = ∫ x in univ, f x * ζ x at h
  rw [setIntegral_univ, setIntegral_univ] at h
  change (∫ x in W, cutoffSource ζ f J x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    Function.notMem_support.mp (fun hy => hx (hsupp hy)))]
  rw [show (fun x => cutoffSource ζ f J x) =
    (fun x => ζ x * f x - vecDot (J x) (classicalGradient ζ x)) from rfl,
    integral_sub h₁ h₂, h]
  simp only [mul_comm (ζ _), sub_self]

end IsotropicDrift.Foundations.Clearing
