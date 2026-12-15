/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CapacityCutoff.Potential
public import PDEFoundation.Sobolev.Ch4.LipschitzH1

/-! # Applying the energy test to a compactly supported ramp

The compactly supported Lipschitz representative gives an (H^1_0) test
whose weak gradient is its classical gradient almost everywhere.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open Set MeasureTheory PDE PDE.Ch4Infra RoughDrift

/-- A cutoff with gradient supported in the quantitatively elliptic region
transfers its Dirichlet energy bound to the potential, with factor eight. -/
theorem potential_energy_le_of_lipschitz_cutoff {d : ℕ} {B G : Set (Vec d)}
    {A : Vec d → Mat d} {κ M : ℝ} (hB : IsOpen B) (hA : IsBoundedCoercive A B κ M)
    (hκ : 0 ≤ κ) (p : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0)
    {ξ : Vec d → ℝ} {L K ℓ : ℝ} (hL : 0 ≤ L) (hlip : EucLip L ξ)
    (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ B)
    (hξ : ∀ᵐ x ∂volume.restrict G, ξ x = 1)
    (hsharp : ∀ᵐ x ∂volumeOn B, classicalGradient ξ x ≠ 0 → ∀ w : Vec d,
      (1 / 2 : ℝ) * vecNormSq w ≤ vecDot w (matVecMul (A x) w) ∧
      vecEuclideanNorm (matVecMul (A x) w) ≤ 2 * vecEuclideanNorm w)
    (hE : (∫ x, vecEuclideanNorm (classicalGradient ξ x) ^ 2) ≤ K * ℓ ^ (d - 2)) :
    (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (p.toH1Function.grad x)) ≤
      (8 * K) * ℓ ^ (d - 2) := by
  let w := lipH10 hB hlip hL hc hs
  have hw : w.toH1Function = lipH1 hB hlip hL hc := lipH10_toH1Function hB hlip hL hc hs
  have h0 : ∀ᵐ x ∂volume.restrict G, w.toH1Function.toFun x = 1 := by
    rwa [hw, lipH1_toFun]
  have h1 : ∀ᵐ x ∂volumeOn B, w.toH1Function.grad x ≠ 0 → ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (A x) v) ∧
      vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v := by
    rwa [hw, lipH1_grad]
  have hpw := potential_energy_le hA hκ p w hp h0 hsol h1
  rw [hw, lipH1_grad] at hpw
  have hi : Integrable (fun x => vecNormSq (classicalGradient ξ x)) volume := by
    have hi := integrableOn_vecNormSq_of_memVectorL2On (lipH1 isOpen_univ hlip hL hc).gradMemL2
    simpa only [lipH1_grad, IntegrableOn, Measure.restrict_univ] using hi
  have hr : (∫ x in B, vecNormSq (classicalGradient ξ x)) ≤
      ∫ x, vecEuclideanNorm (classicalGradient ξ x) ^ 2 := by
    simp only [vecEuclideanNorm_sq]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hi
  rw [mul_assoc]
  exact hpw.trans (mul_le_mul_of_nonneg_left (hr.trans hE) (by norm_num))

end IsotropicDrift.Foundations.CapacityCutoff
