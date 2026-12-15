/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.PDE.Ch4.ProductTest
import PDEFoundation.Sobolev.Ch4.LipschitzProduct

/-!
# Divergence of a cutoff current

The mean-zero datum and product rule in Section 11 of an earlier version use the test
`χ` or `-χ(x_i) ω_i`. The current and the datum are extended by zero.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PDE.Ch4Infra

variable {d : ℕ} {B : Set (Vec d)} {χ : Vec d → ℝ} {Y : Vec d → Vec d} {L M : ℝ}

/-- The datum for a compact cutoff has zero mean on its annular support,
as used to apply the lift in Section 11 of an earlier version. -/
theorem integral_cutoff_datum_eq_zero (hB : IsOpen B)
    (hχ : EucLip L χ) (hL : 0 ≤ L) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ B)
    (hY : ∀ v : H10Function B, ∫ x in B, vecDot (Y x) (v.grad x) = 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hgrad : ∀ᵐ x ∂volume.restrict B, x ∉ A → classicalGradient χ x = 0) :
    (∫ x in A, vecDot (classicalGradient χ x) (Y x)) = 0 := by
  have h := hY (lipH10 hB hχ hL hc hs)
  change (∫ x in B, vecDot (Y x) (classicalGradient χ x)) = 0 at h
  simp only [vecDot_comm (classicalGradient χ _) (Y _)]
  rw [← Measure.restrict_restrict_of_subset (μ := volume) hAB, ← integral_indicator hA]
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hgrad] with x hx
  by_cases ha : x ∈ A
  · rw [indicator_of_mem ha]
  · rw [indicator_of_notMem ha, hx ha]
    simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The divergence of a cutoff times the solenoidal current is the
cutoff datum, with the sign of Section 11 of an earlier version. -/
theorem isWeakDivergence_cutoff_current (hB : IsOpen B) (hχ : EucLip L χ)
    (hL : 0 ≤ L) (hM : ∀ x, |χ x| ≤ M) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ B)
    (hY : MemVectorL2On B Y)
    (hsol : ∀ v : H10Function B, ∫ x in B, vecDot (Y x) (v.grad x) = 0) :
    IsWeakDivergence (B.indicator fun x => χ x • Y x)
      (B.indicator fun x => vecDot (classicalGradient χ x) (Y x)) := by
  have hEl : AEStronglyMeasurable χ volume := (hχ.continuous hL).aestronglyMeasurable
  have hχTop : MemLp χ ⊤ (volume.restrict B) :=
    memLp_top_of_bound (hEl.mono_measure Measure.restrict_le_self) M
      (ae_of_all _ fun x => (Real.norm_eq_abs (χ x)).symm ▸ hM x)
  have hJ : MemLp (fun x => χ x • Y x) 2 (volume.restrict B) := by
    refine memLp_pi_iff.mpr fun i => ?_
    exact hχTop.fun_mul (hY i)
  have hf : MemLp (fun x => vecDot (classicalGradient χ x) (Y x)) 2 (volume.restrict B) := by
    unfold vecDot
    refine memLp_finsetSum _ fun i _ => ?_
    have hgrad : MemLp (fun x => classicalGradient χ x i) ⊤ (volume.restrict B) :=
      (memLp_top_of_bound (EucLip.aestronglyMeasurable_partialDeriv i) L
        (hχ.ae_abs_partialDeriv_le hL i)).mono_measure Measure.restrict_le_self
    exact hgrad.fun_mul (hY i)
  refine ⟨((memLp_indicator_iff_restrict hB.measurableSet).mpr hJ).locallyIntegrable (by norm_num),
    ((memLp_indicator_iff_restrict hB.measurableSet).mpr hf).locallyIntegrable (by norm_num), ?_⟩
  intro φ hφ hφc
  let v := H10Function.ofContDiff isOpen_univ hφ hφc (subset_univ _)
  let w := v.toH1Function.restrict hB (subset_univ B)
  obtain ⟨_, _, hq⟩ := integral_vecDot_productTest_lip hB hY w hχ hL hM hc hs
  rw [hsol] at hq
  have hl : (fun x => vecDot ((B.indicator fun y => χ y • Y y) x) (classicalGradient φ x)) =
      B.indicator (fun x => χ x * vecDot (Y x) (classicalGradient φ x)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [Pi.smul_apply, smul_eq_mul, vecDot, Finset.mul_sum, mul_assoc]
    · simp only [indicator_of_notMem hx, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hr : (fun x => (B.indicator fun y => vecDot (classicalGradient χ y) (Y y)) x * φ x) =
      B.indicator (fun x => φ x * vecDot (Y x) (classicalGradient χ x)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm, vecDot_comm]
    · simp only [indicator_of_notMem hx, zero_mul]
  change (∫ x, (B.indicator fun y => vecDot (classicalGradient χ y) (Y y)) x * φ x) =
    -∫ x, vecDot ((B.indicator fun y => χ y • Y y) x) (classicalGradient φ x)
  rw [hl, hr, integral_indicator hB.measurableSet, integral_indicator hB.measurableSet]
  change 0 = (∫ x in B, χ x * vecDot (Y x) (classicalGradient φ x)) +
    ∫ x in B, φ x * vecDot (Y x) (classicalGradient χ x) at hq
  exact eq_neg_of_add_eq_zero_right hq.symm

end IsotropicDrift.Foundations.PatchCore
