/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.WeakTesting
public import IsotropicDrift.Foundations.HarnackTools.TestFunctions
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Foundations.HarnackCore.PowerChain
import IsotropicDrift.Foundations.HarnackCore.LevelGradient
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The capped power testing identity

The four terms of the weak equation in Section 9.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem power_pairing {d : ℕ} (A : Mat d) (v b w : Vec d)
    {h ξ G Z G' Z' γ₀ γ₁ γ₂ : ℝ} (hG : h * G = Z ^ 2)
    (h₀ : G' = γ₀ * Z' ^ 2) (h₁ : G = γ₁ * Z * Z') (h₂ : h * G' = γ₂ * Z * Z') :
    let g := Z' • v
    vecDot (matVecMul A.transpose v + h • b) ((ξ ^ 2 * G') • v + (2 * ξ * G) • w) =
      γ₀ * (ξ ^ 2 * vecDot g (matVecMul (symmPart A) g)) +
      (2 * γ₁) * (ξ * Z * vecDot w (matVecMul A.transpose g)) +
      γ₂ * (ξ ^ 2 * Z * vecDot b g) +
      2 * (ξ * Z ^ 2 * vecDot b w) := by
  dsimp only
  have htr : vecDot (matVecMul A.transpose v) v = vecDot v (matVecMul (symmPart A) v) := by
    rw [vecDot_symmPart_matVecMul, vecDot_comm (matVecMul A.transpose v)]
    change v ⬝ᵥ A.transpose.mulVec v = v ⬝ᵥ A.mulVec v
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose A, dotProduct_comm]
  have he : ∀ (M : Mat d) (c : ℝ), matVecMul M (c • v) = c • matVecMul M v :=
    fun M c => Matrix.mulVec_smul M c v
  simp only [he, show ∀ x y : Vec d, vecDot x y = x ⬝ᵥ y from fun _ _ => rfl,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change matVecMul A.transpose v ⬝ᵥ v = v ⬝ᵥ matVecMul (symmPart A) v at htr
  rw [htr, dotProduct_comm (matVecMul A.transpose v) w]
  linear_combination
    ξ ^ 2 * (v ⬝ᵥ matVecMul (symmPart A) v) * h₀ +
      2 * ξ * (w ⬝ᵥ matVecMul A.transpose v) * h₁ +
      ξ ^ 2 * (b ⬝ᵥ v) * h₂ + 2 * ξ * (b ⬝ᵥ w) * hG

private theorem testG_mul_eq_at_cap {t N : ℝ} (hN : 0 < N) :
    N * testG t N N = testZ t N N ^ 2 := by
  by_cases ht : t < 1
  · rw [testG, testZ, ite_eq_left ht, ite_eq_left ht, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    have he : (t / 2) * (↑(2 : ℕ) : ℝ) = t := by push_cast; ring
    rw [he, show t = 1 + (t - 1) by ring, Real.rpow_add hN, Real.rpow_one]
    ring_nf
  · rw [testG, testZ, ite_eq_right ht, ite_eq_right ht, min_self, mul_pow]
    have he : (N ^ ((t - 2) / 2)) ^ 2 = N ^ (t - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 1
      push_cast
      ring
    rw [he]
    ring

/-- The integral testing identity of Section 9, with the
coefficients of both branches of the capped powers retained. -/
theorem exists_power_test_identity {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {A : Vec d → Mat d} {b : Vec d → Vec d}
    (hflux : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x))
    (hsol : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0)
    {a N t : ℝ} (ha : 0 < a) (haN : a < N) (hlow : ∀ᵐ x ∂volume.restrict U, a < u.toFun x)
    (ht : t ≠ 0)
    {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξb : ∀ x, |ξ x| ≤ 1) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) :
    ∃ Z : H1Function U, Z.toFun =ᵐ[volume.restrict U] (fun x => testZ t N (u.toFun x)) ∧
      (∫ x in U,
        testGamma0 t N (u.toFun x) * (ξ x ^ 2 * vecDot (Z.grad x)
          (matVecMul (symmPart (A x)) (Z.grad x))) +
        (2 * testGamma1 t N (u.toFun x)) * (ξ x * Z.toFun x *
          vecDot (classicalGradient ξ x) (matVecMul (A x).transpose (Z.grad x))) +
        testGamma2 t N (u.toFun x) * (ξ x ^ 2 * Z.toFun x * vecDot (b x) (Z.grad x)) +
        2 * (ξ x * Z.toFun x ^ 2 * vecDot (b x) (classicalGradient ξ x))) = 0 := by
  obtain ⟨G, Z, hGZ⟩ := exists_power_compositions hU hfin u ha haN hlow
  refine ⟨Z, hGZ.mono (fun _ hx => hx.2.1), ?_⟩
  refine (integral_congr_ae ?_).trans (flux_test_sq hU hflux hsol G hξ hL hξb hξc hξU)
  filter_upwards [hlow, hGZ, ae_grad_eq_zero_on_level hU hfin u N] with x hx hGZx hlevel
  obtain ⟨hG, hZ, hG', hZ'⟩ := hGZx
  rw [hG, hZ, hG', hZ', smul_smul]
  by_cases hN : u.toFun x = N
  · rw [hlevel hN, hN]
    simp only [show ∀ v w : Vec d, vecDot v w = v ⬝ᵥ w from fun _ _ => rfl,
      show ∀ M : Mat d, matVecMul M 0 = 0 from Matrix.mulVec_zero,
      smul_zero, zero_add, dotProduct_zero, mul_zero,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← testG_mul_eq_at_cap (ha.trans haN)]
    ring
  · obtain ⟨hG₀, h₀, h₁, h₂⟩ := test_identities ht (ha.trans haN) (ha.trans hx) hN
    exact (power_pairing (A x) (u.grad x) (b x) (classicalGradient ξ x) (ξ := ξ x)
      hG₀ h₀ h₁ h₂).symm

end IsotropicDrift.Foundations.HarnackCore

end
