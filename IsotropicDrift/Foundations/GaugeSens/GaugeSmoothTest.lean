/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GaugeSens.GaugeIdentities
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-! # Gauge identities against smooth compactly supported tests -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q D : Set (Vec d)}

/-- Section 12, the distributional formulation of the two gauge identities. -/
theorem gauge_sensitivity_weak_identities_of_smooth_test (hd : 3 ≤ d) (hD : IsOpen D) (hDQ : D ⊆ Q)
    {aPlus aMinus : Vec d → Mat d} (haPlus : IsCGData Q aPlus) (haMinus : IsCGData Q aMinus)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeOn D, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aPlus x)) ξ) ∧
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aMinus x)) ξ))
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d} {j : Vec d → Mat d}
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hχ : Construction.IsW1pLocOn D (2 * d : ℕ) χ Dχ)
    (hj : ∀ i k, Construction.IsW1pLocOn D (2 * d : ℕ) (fun x => j x i k) (Dj i k))
    (hrel : ∀ᵐ x ∂volumeOn D, 0 < χ x ∧ (j x).transpose = -j x ∧
      aPlus x = χ x • aMinus x - j x)
    (uPlus uMinus : H1Function Q)
    (huPlus : ∀ ψ : H10Function Q,
      (∫ x in Q, vecDot (matVecMul (aPlus x) (uPlus.grad x)) (ψ.grad x)) = 0)
    (huMinus : ∀ ψ : H10Function Q,
      (∫ x in Q, vecDot (matVecMul (aMinus x) (uMinus.grad x)) (ψ.grad x)) = 0)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) :
    let G := fun x k => matVecMul (aMinus x).transpose (Dχ x) k - ∑ i, Dj i k x i
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uMinus.grad x)) (fun i => (fderiv ℝ φ x) (basisVec i))) =
      -(∫ x in D, φ x * vecDot (G x) (uMinus.grad x)) ∧
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uPlus.grad x)) (fun i => (fderiv ℝ φ x) (basisVec i))) =
      -(∫ x in D, φ x * vecDot (fun i => G x i / χ x) (uPlus.grad x)) := by
  have hQ := (isCGData_iff_exists_ellipticOn.mp haPlus).1
  let ψ := H10Function.ofContDiff hQ hφ hφc (hφD.trans hDQ)
  have hf : ψ.toFun = φ := H10Function.ofContDiff_toFun ..
  have hg : ψ.grad = fun x i => (fderiv ℝ φ x) (basisVec i) :=
    H10Function.ofContDiff_grad ..
  have h := gauge_sensitivity_weak_identities hd hD hDQ haPlus haMinus hlam hell hχ hj hrel
    uPlus uMinus huPlus huMinus ψ (hf.symm ▸ hφc) (hf.symm ▸ hφD)
  simpa only [hf, hg] using h

end IsotropicDrift.Foundations.GaugeSens
