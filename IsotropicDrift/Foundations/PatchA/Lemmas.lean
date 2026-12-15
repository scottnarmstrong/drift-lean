/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# General facts on supports, `L^p` and weak divergences

Elementary facts used to assemble the current of Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ}

/-- A function vanishing almost everywhere off a set of finite measure keeps its integrability at
every smaller exponent. -/
theorem memLp_of_ae_eq_zero_off {E : Type*} [NormedAddCommGroup E] {μ : Measure (Vec d)}
    {p q : ℝ≥0∞} (hpq : p ≤ q) {g : Vec d → E} {S : Set (Vec d)} (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hg : MemLp g q (μ.restrict S)) (h0 : ∀ᵐ x ∂μ, x ∉ S → g x = 0) :
    MemLp g p μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have h : MemLp (S.indicator g) p μ :=
    (memLp_indicator_iff_restrict hS).mpr (hg.mono_exponent hpq)
  refine h.ae_eq ?_
  filter_upwards [h0] with x hx
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS, hx hxS]

/-- The pairing of a locally integrable field with the gradient of a smooth compactly supported
function is integrable. -/
theorem integrable_vecDot_testGradient {J : Vec d → Vec d} (hJ : LocallyIntegrable J volume)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => vecDot (J x) (fun i => fderiv ℝ φ x (basisVec i))) volume := by
  unfold vecDot
  refine integrable_finsetSum _ fun i _ => ?_
  have hJi : LocallyIntegrable (fun x => J x i) volume := by
    intro x
    obtain ⟨s, hs, hi⟩ := hJ x
    exact ⟨s, hs, Integrable.eval hi i⟩
  have hg : Continuous (fun x => fderiv ℝ φ x (basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hJi.integrable_smul_right_of_hasCompactSupport hg
    (hc.fderiv_apply (𝕜 := ℝ) (basisVec i))

/-- Weak divergences are linear over finite sums. -/
theorem isWeakDivergence_sum {ι : Type*} (s : Finset ι) (k : ι → ℝ)
    {J : ι → Vec d → Vec d} {f : ι → Vec d → ℝ}
    (h : ∀ i ∈ s, IsWeakDivergence (J i) (f i)) :
    IsWeakDivergence (fun x => ∑ i ∈ s, k i • J i x) (fun x => ∑ i ∈ s, k i * f i x) := by
  have hJ : LocallyIntegrable (fun x => ∑ i ∈ s, k i • J i x) volume :=
    locallyIntegrable_finsetSum _ fun i hi => (h i hi).1.smul (k i)
  have hf : LocallyIntegrable (fun x => ∑ i ∈ s, k i * f i x) volume :=
    locallyIntegrable_finsetSum _ fun i hi => (h i hi).2.1.smul (k i)
  refine ⟨hJ, hf, fun φ hφ hc => ?_⟩
  have hfint (i : ι) (hi : i ∈ s) : Integrable (fun x => k i * (f i x * φ x)) volume :=
    ((h i hi).2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc).const_mul (k i)
  have hJint (i : ι) (hi : i ∈ s) : Integrable (fun x =>
      k i * vecDot (J i x) (fun j => fderiv ℝ φ x (basisVec j))) volume :=
    (integrable_vecDot_testGradient (h i hi).1 hφ hc).const_mul (k i)
  have h1 : (fun x => (∑ i ∈ s, k i * f i x) * φ x) =
      fun x => ∑ i ∈ s, k i * (f i x * φ x) := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have h2 : (fun x => vecDot (∑ i ∈ s, k i • J i x) (fun j => fderiv ℝ φ x (basisVec j))) =
      fun x => ∑ i ∈ s, k i * vecDot (J i x) (fun j => fderiv ℝ φ x (basisVec j)) := by
    funext x
    simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1, h2, integral_finsetSum _ hfint, integral_finsetSum _ hJint, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, integral_const_mul, (h i hi).2.2 φ hφ hc, mul_neg]

/-- The weak divergence may be changed on a null set. -/
theorem isWeakDivergence_congr_ae {J : Vec d → Vec d} {f g : Vec d → ℝ}
    (h : IsWeakDivergence J f) (hfg : f =ᵐ[volume] g) : IsWeakDivergence J g := by
  refine ⟨h.1, h.2.1.congr hfg, fun φ hφ hc => ?_⟩
  rw [← h.2.2 φ hφ hc]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

end IsotropicDrift.Foundations.PatchA
