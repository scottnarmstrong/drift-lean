/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GaugeSens.GaugeIdentities
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-! # Gauge identities for tests with almost-everywhere compact support -/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q D : Set (Vec d)}

/-- Section 12, `e.S.gauge`. The two divergence identities in weak form,
for zero-trace tests that vanish almost everywhere off a compact subset of the unchanged open set. -/
theorem gauge_sensitivity_weak_identities_of_ae_compact_support (hd : 3 ≤ d) (hD : IsOpen D) (hDQ : D ⊆ Q)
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
    (φ : H10Function Q) {K : Set (Vec d)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hφ : ∀ᵐ x ∂volumeOn Q, x ∉ K → φ.toFun x = 0) :
    let G := fun x k => matVecMul (aMinus x).transpose (Dχ x) k - ∑ i, Dj i k x i
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uMinus.grad x)) (φ.grad x)) =
      -(∫ x in D, φ.toFun x * vecDot (G x) (uMinus.grad x)) ∧
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uPlus.grad x)) (φ.grad x)) =
      -(∫ x in D, φ.toFun x * vecDot (fun i => G x i / χ x) (uPlus.grad x)) := by
  let f := K.indicator φ.toFun
  have he : φ.toFun =ᵐ[volumeOn Q] f := by
    filter_upwards [hφ] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h _).symm
    · rw [show f x = 0 from indicator_of_notMem h _]
      exact hx h
  let ψ : H10Function Q :=
    { φ with
      toFun := f
      memL2 := (show MemLp φ.toFun 2 (volumeOn Q) from φ.memL2).ae_eq he
      hasWeakGradient := SobolevAdapt.hasWeakGradientOn_congr_ae φ.hasWeakGradient he EventuallyEq.rfl
      tendsto_approx := by
        convert φ.tendsto_approx using 1
        funext n
        exact eLpNorm_congr_ae (he.mono fun x hx => congrArg (fun y => φ.approx n x - y) hx.symm) }
  have hs : tsupport f ⊆ K := closure_minimal support_indicator_subset hK.isClosed
  have h := gauge_sensitivity_weak_identities hd hD hDQ haPlus haMinus hlam hell hχ hj hrel
    uPlus uMinus huPlus huMinus ψ (hK.of_isClosed_subset (isClosed_tsupport f) hs) (hs.trans hKD)
  have heD : φ.toFun =ᵐ[volumeOn D] f := ae_mono (Measure.restrict_mono_set volume hDQ) he
  dsimp only at h ⊢
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩ <;>
    apply congrArg Neg.neg <;> apply integral_congr_ae <;>
    exact heD.mono (fun x hx => congrArg (fun y => y * _) hx.symm)

end IsotropicDrift.Foundations.GaugeSens
