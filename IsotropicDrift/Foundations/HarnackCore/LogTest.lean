/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.WeakTesting
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Foundations.Truncation.LogComposition
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The reciprocal test for logarithmic energy

The Sobolev logarithm and the weak test in Section 9 of an earlier version.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

private theorem lipschitzWith_inv_max {a : ℝ} (ha : 0 < a) :
    LipschitzWith (Real.toNNReal (a ^ 2)⁻¹) (fun t : ℝ => (max t a)⁻¹) := by
  have h : LipschitzOnWith (Real.toNNReal (a ^ 2)⁻¹) (fun t : ℝ => t⁻¹) (Ici a) := by
    apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun t => -(t ^ 2)⁻¹)
      (fun t ht => (hasDerivAt_inv (ha.trans_le ht).ne').hasDerivWithinAt)
    intro t ht
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg _))]
    exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le ht _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (h.dist_le_mul _ (le_max_right x a) _ (le_max_right y a)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.toNNReal _).coe_nonneg
  simpa only [NNReal.coe_one, one_mul, id_eq] using
    (LipschitzWith.id.max_const a).dist_le_mul x y

private theorem deriv_inv_max {a t : ℝ} (ha : 0 < a) (ht : a < t) :
    deriv (fun s : ℝ => (max s a)⁻¹) t = -(t⁻¹ ^ 2) := by
  have he : (fun s : ℝ => (max s a)⁻¹) =ᶠ[𝓝 t] fun s => s⁻¹ :=
    (lt_mem_nhds ht).mono fun _ hs => by simp only [max_eq_left hs.le]
  rw [he.deriv_eq, (hasDerivAt_inv (ha.trans ht).ne').deriv, inv_pow]

private theorem log_pairing {d : ℕ} (A : Mat d) (v b w : Vec d) {h ζ : ℝ}
    (hh : 0 < h) :
    let g := h⁻¹ • v
    vecDot ((ζ ^ 2 * (-h⁻¹ ^ 2)) • v + (h⁻¹ * (2 * ζ)) • w)
        (matVecMul (matTranspose A) v + h • b) =
      -(ζ ^ 2 * vecDot g (matVecMul (symmPart A) g)) +
      2 * (ζ * vecDot w (matVecMul (matTranspose A) g)) +
      2 * (ζ * vecDot b w) - (ζ ^ 2 * vecDot b g) := by
  dsimp only
  have htr (g : Vec d) :
      vecDot g (matVecMul (matTranspose A) g) = vecDot g (matVecMul A g) := by
    change g ⬝ᵥ A.transpose.mulVec g = g ⬝ᵥ A.mulVec g
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose A, dotProduct_comm]
  rw [vecDot_symmPart_matVecMul, ← htr, vecDot_comm b w, vecDot_comm b (h⁻¹ • v)]
  simp only [show ∀ x y : Vec d, vecDot x y = x ⬝ᵥ y from fun _ _ => rfl,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    show ∀ a : ℝ, matVecMul (matTranspose A) (a • v) =
      a • matVecMul (matTranspose A) v from fun a => Matrix.mulVec_smul _ _ _]
  field_simp
  ring

/-- The cutoff reciprocal test `ζ²/h` in Section 9 of an earlier version and the weak
gradient of `log h`, for the solution with a positive lower floor. -/
theorem exists_log_test_identity {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {A : Vec d → Mat d} {b : Vec d → Vec d}
    (hflux : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x))
    (hsol : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0)
    {a : ℝ} (ha : 0 < a) (hlow : ∀ᵐ x ∂volume.restrict U, a < u.toFun x)
    {ζ : Vec d → ℝ} {L : ℝ} (hζ : EucLip L ζ) (hL : 0 ≤ L)
    (hζb : ∀ x, |ζ x| ≤ 1) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) :
    ∃ l : H1Function U, l.toFun =ᵐ[volume.restrict U] (fun x => Real.log (u.toFun x)) ∧
      l.grad =ᵐ[volume.restrict U] (fun x => (u.toFun x)⁻¹ • u.grad x) ∧
      (∫ x in U,
        -(ζ x ^ 2 * vecDot (l.grad x) (matVecMul (symmPart (A x)) (l.grad x))) +
        2 * (ζ x * vecDot (classicalGradient ζ x) (matVecMul (A x).transpose (l.grad x))) +
        2 * (ζ x * vecDot (b x) (classicalGradient ζ x)) -
        (ζ x ^ 2 * vecDot (b x) (l.grad x))) = 0 := by
  let l := SobolevAdapt.compLipschitz hU u (lipschitzWith_clampedLog ha) (Or.inr hfin)
  let v := SobolevAdapt.compLipschitz hU u (lipschitzWith_inv_max ha) (Or.inr hfin)
  have hlg : l.grad =ᵐ[volume.restrict U] (fun x => (u.toFun x)⁻¹ • u.grad x) := by
    filter_upwards [hlow] with x hx
    funext i
    change deriv (clampedLog a) (u.toFun x) * u.grad x i = (u.toFun x)⁻¹ * u.grad x i
    rw [deriv_clampedLog_of_lt ha hx]
  refine ⟨l, hlow.mono (fun x hx => congrArg Real.log (max_eq_left hx.le)), hlg, ?_⟩
  refine (integral_congr_ae ?_).trans (flux_test_sq hU hflux hsol v hζ hL hζb hζc hζU)
  filter_upwards [hlow, hlg] with x hx hg
  have hval : v.toFun x = (u.toFun x)⁻¹ := by
    change (max (u.toFun x) a)⁻¹ = _
    rw [max_eq_left hx.le]
  have hgrad : v.grad x = (-((u.toFun x)⁻¹ ^ 2)) • u.grad x := by
    funext i
    change deriv (fun s : ℝ => (max s a)⁻¹) (u.toFun x) * u.grad x i = _
    rw [deriv_inv_max ha hx]
    rfl
  rw [hg, hval, hgrad, smul_smul, mul_comm (2 * ζ x),
    vecDot_comm (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x)]
  exact (log_pairing (A x) (u.grad x) (b x) (classicalGradient ζ x) (ζ := ζ x) (ha.trans hx)).symm

end IsotropicDrift.Foundations.HarnackCore

end
