/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Foundations.DeRham.CurrentCutoff

/-!
# The ambient divergence identity in one sweep ball

The product test is supported strictly inside the ball. The cutoff
term, the zero-extended Neumann gradient and the segment current
then cancel as in Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem integrable_vec_test {μ : Measure (Vec d)} [IsLocallyFiniteMeasure μ]
    {F : Vec d → Vec d} (hF : ∀ i, LocallyIntegrable (fun x => F x i) μ)
    (φ : WeakTestFunction (univ : Set (Vec d))) :
    Integrable (fun x => ∑ i, F x i * φ.partialDeriv i x) μ := by
  apply integrable_finsetSum
  intro i _
  change Integrable (fun x => F x i * fderiv ℝ φ.toFun x (basisVec i)) μ
  simpa only [smul_eq_mul] using (hF i).integrable_smul_right_of_hasCompactSupport
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))

/-- The ambient divergence of an interior cutoff of a solenoidal
current is its scalar cutoff source (Section 8). -/
theorem has_divergence_cutoff_of_solenoidalOn {U : Set (Vec d)} {η : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ U)
    {F : Vec d → Vec d} (hF : ∀ i, LocallyIntegrable (fun x => F x i) (volume.restrict U))
    (hsol : IsDivFreeOn U F) :
    has_divergence (fun x => η x • F x) (cutoffDivergence η F) := by
  intro φ
  let ψ := η * φ.toFun
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hη.mul φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  have hψs : tsupport ψ ⊆ U := by
    apply (closure_minimal _ (isClosed_tsupport η)).trans hηs
    intro x hx
    apply subset_tsupport
    intro hzero
    apply hx
    change η x * φ x = 0
    rw [hzero, zero_mul]
  have hχF (i : Fin d) :
      LocallyIntegrable (fun x => (η x • F x) i) (volume.restrict U) := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using
      LocallyIntegrable.continuous_mul hη.continuous (hF i)
  have hD : LocallyIntegrable (cutoffDivergence η F) (volume.restrict U) := by
    unfold cutoffDivergence
    apply locallyIntegrable_finsetSum
    intro i _
    exact LocallyIntegrable.mul_continuous
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hF i)
  have he (x : Vec d) : vecDot (F x) (classicalGradient ψ x) =
      (∑ i, (η x • F x) i * φ.partialDeriv i x) + cutoffDivergence η F x * φ x := by
    unfold vecDot cutoffDivergence
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change F x i * fderiv ℝ (η * φ.toFun) x (basisVec i) = _
    rw [fderiv_mul (hη.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.smul_apply, WeakTestFunction.partialDeriv]
    ring
  have hh := hsol.2 ψ hψ hψc hψs
  change (∫ x in U, vecDot (F x) (classicalGradient ψ x)) = 0 at hh
  simp_rw [he] at hh
  have hTest : Integrable (fun x => cutoffDivergence η F x * φ x) (volume.restrict U) :=
    hD.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  rw [integral_add (integrable_vec_test hχF φ) hTest] at hh
  have hleft : (∫ x in U, ∑ i, (η x • F x) i * φ.partialDeriv i x) =
      ∫ x, ∑ i, (η x • F x) i * φ.partialDeriv i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero := image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h))
    simp only [hzero, zero_smul, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hright : (∫ x in U, cutoffDivergence η F x * φ x) =
      ∫ x, cutoffDivergence η F x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero := fderiv_of_notMem_tsupport ℝ (fun h => hx (hηs h))
    simp only [cutoffDivergence, hzero, zero_apply, mul_zero, Finset.sum_const_zero, zero_mul]
  rw [hleft, hright] at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Opposite scalar divergences of the two corrections give the
solenoidal field (H_\gamma) of Section 8 by the product identity. -/
theorem oneBall_solenoidal {U : Set (Vec d)} {η : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ U)
    {F w v : Vec d → Vec d} {g : Vec d → ℝ}
    (hF : ∀ i, LocallyIntegrable (fun x => F x i) (volume.restrict U))
    (hηF : ∀ i, LocallyIntegrable (fun x => (η x • F x) i) volume)
    (hw : ∀ i, LocallyIntegrable (fun x => w x i) volume)
    (hv : ∀ i, LocallyIntegrable (fun x => v x i) volume)
    (hg : LocallyIntegrable g volume) (hs : LocallyIntegrable (cutoffDivergence η F) volume)
    (hsol : IsDivFreeOn U F) (hdivw : has_divergence w (-g))
    (hdivv : has_divergence v (cutoffDivergence η F - g)) :
    is_solenoidal (fun x => η x • F x + w x - v x) := by
  intro φ
  have hA := has_divergence_cutoff_of_solenoidalOn hη hηs hF hsol φ
  have hB := hdivw φ
  have hC := hdivv φ
  have hS : (fun x => ∑ i, (η x • F x + w x - v x) i * φ.partialDeriv i x) =
      fun x => ((∑ i, (η x • F x) i * φ.partialDeriv i x) +
        ∑ i, w x i * φ.partialDeriv i x) - ∑ i, v x i * φ.partialDeriv i x := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  let A : Vec d → ℝ := fun x => ∑ i, (η x • F x) i * φ.partialDeriv i x
  let B : Vec d → ℝ := fun x => ∑ i, w x i * φ.partialDeriv i x
  let C : Vec d → ℝ := fun x => ∑ i, v x i * φ.partialDeriv i x
  rw [hS]
  change (∫ x, (A + B) x - C x) = 0
  have hAi : Integrable A := integrable_vec_test hηF φ
  have hBi : Integrable B := integrable_vec_test hw φ
  have hCi : Integrable C := integrable_vec_test hv φ
  rw [integral_sub (hAi.add hBi) hCi]
  change (∫ x, A x + B x) - (∫ x, C x) = 0
  rw [integral_add hAi hBi]
  change (∫ x, A x) + (∫ x, B x) - (∫ x, C x) = 0
  change (∫ x, A x) = _ at hA
  change (∫ x, B x) = _ at hB
  change (∫ x, C x) = _ at hC
  rw [hA, hB, hC]
  have hgφ : Integrable (fun x => g x * φ x) :=
    hg.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hsφ : Integrable (fun x => cutoffDivergence η F x * φ x) :=
    hs.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg, Pi.sub_apply, sub_mul]
  rw [integral_sub hsφ hgφ]
  ring

end IsotropicDrift.Foundations.SweepCore
