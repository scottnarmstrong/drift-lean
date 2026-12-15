/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.RoundSecondOrderBound
public import IsotropicDrift.Foundations.Neumann.FluxAffine
import PDEFoundation.Sobolev.W1p.Affine
import PDEFoundation.Sobolev.H1.GradientLpUpgrade

/-!
# Radius factors in the scalar Neumann estimate

The (L^p) Hessian bound in the Neumann problem is scale invariant, and the gradient
bound acquires one power of the radius. The same affine map transports
the representatives and their weak gradients.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem eLpNorm_const_mul_of_nonneg (p : ℝ≥0∞) (μ : Measure (Vec d))
    (g : Vec d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    eLpNorm (fun x => R * g x) p μ = ENNReal.ofReal R * eLpNorm g p μ := by
  change eLpNorm (R • g) p μ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hR]

private theorem transport_second_order_bound {p C : ℝ}
    (hTemplate : ∀ (v : H1Function U) {f : Vec d → ℝ} (_ : IsWeakSolution v f 0)
      (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      ∀ i : Fin d, ∃ D : W1pFunction U (ENNReal.ofReal p), D.toFun = (fun x => v.grad x i) ∧
        w1pNorm U p D ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U))
    (z : Vec d) {R : ℝ} (hR : 0 < R) {u : H1Function (translateSet z (R • U))}
    {f : Vec d → ℝ} (hu : IsWeakSolution u f 0)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (translateSet z (R • U)))) (i : Fin d) :
    let A := translateSet z (R • U)
    ∃ D : W1pFunction A (ENNReal.ofReal p), D.toFun = (fun x => u.grad x i) ∧
      eLpNorm D.toFun (ENNReal.ofReal p) (volumeOn A) ≤
        ENNReal.ofReal C * ENNReal.ofReal R * eLpNorm f (ENNReal.ofReal p) (volumeOn A) ∧
      eLpNorm (fun x => vecEuclideanNorm (D.grad x)) (ENNReal.ofReal p) (volumeOn A) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn A) := by
  let A := translateSet z (R • U)
  let q := ENNReal.ofReal p
  let T := fun x : Vec d => R • x + z
  obtain ⟨v, hv, hEq⟩ := hu.pullback_affine z hR
  have hz : (fun x => (0 : Vec d → Vec d) (T x)) = 0 := by
    funext x
    exact (Pi.zero_apply (M := fun _ : Vec d => Vec d) (T x))
  change IsWeakSolution v (fun x => R * f (T x)) (fun x => (0 : Vec d → Vec d) (T x)) at hEq
  rw [hz] at hEq
  have hf' : MemLp (fun x => R * f (T x)) q (volumeOn U) :=
    ((memLp_comp_affine_iff z hR f).mpr hf).const_mul R
  obtain ⟨D, hD, hBound⟩ := hTemplate v hEq hf' i
  let DD : W1pFunction A q := ((R⁻¹ : ℝ) • D.dilate hR).translate z
  have hV (x : Vec d) : DD.toFun (T x) = D.toFun x := by
    dsimp only [DD, T]
    rw [W1pFunction.translate_toFun, add_sub_cancel_right, W1pFunction.smul_toFun]
    change R⁻¹ * (D.dilate hR).toFun (R • x) = D.toFun x
    rw [W1pFunction.dilate_toFun, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  have hG (x : Vec d) : DD.grad (T x) = R⁻¹ • D.grad x := by
    dsimp only [DD, T]
    rw [W1pFunction.translate_grad, add_sub_cancel_right, W1pFunction.smul_grad]
    change R⁻¹ • (D.dilate hR).grad (R • x) = _
    rw [W1pFunction.dilate_grad, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hSurj : Function.Surjective T := by
    intro y
    refine ⟨R⁻¹ • (y - z), ?_⟩
    simp only [T, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  have hDD : DD.toFun = (fun x => u.grad x i) := by
    funext y
    obtain ⟨x, rfl⟩ := hSurj y
    rw [hV, hD, hv]
  let k : ℝ≥0∞ := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / q.toReal)
  have hk : 0 < k := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  have hkTop : k ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hN (g : Vec d → ℝ) :
      eLpNorm (fun x => g (T x)) q (volumeOn U) = k * eLpNorm g q (volumeOn A) :=
    eLpNorm_comp_affine_eq z hR q g
  have hfN : eLpNorm (fun x => R * f (T x)) q (volumeOn U) =
      ENNReal.ofReal R * (k * eLpNorm f q (volumeOn A)) := by
    rw [eLpNorm_const_mul_of_nonneg _ _ _ hR.le, hN]
  have hBV : eLpNorm D.toFun q (volumeOn U) ≤
      ENNReal.ofReal C * eLpNorm (fun x => R * f (T x)) q (volumeOn U) :=
    (le_add_right le_rfl).trans hBound
  have hBG : eLpNorm (fun x => vecEuclideanNorm (D.grad x)) q (volumeOn U) ≤
      ENNReal.ofReal C * eLpNorm (fun x => R * f (T x)) q (volumeOn U) :=
    (le_add_left le_rfl).trans hBound
  refine ⟨DD, hDD, ?_, ?_⟩
  · apply (ENNReal.mul_le_mul_iff_right hk.ne' hkTop).mp
    rw [← hN]
    rw [hfN] at hBV
    have he : (fun x => DD.toFun (T x)) = D.toFun := funext hV
    rw [he]
    exact hBV.trans_eq (by ac_rfl)
  · apply (ENNReal.mul_le_mul_iff_right hk.ne' hkTop).mp
    rw [← hN]
    have he : (fun x => vecEuclideanNorm (DD.grad (T x))) =
        fun x => R⁻¹ * vecEuclideanNorm (D.grad x) := by
      funext x
      rw [hG, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    rw [he, eLpNorm_const_mul_of_nonneg _ _ _ (inv_nonneg.mpr hR.le)]
    rw [hfN] at hBG
    have hp : ENNReal.ofReal R⁻¹ * ENNReal.ofReal R = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]
    exact (mul_le_mul_right hBG (ENNReal.ofReal R⁻¹)).trans_eq (by
      calc
        _ = (ENNReal.ofReal R⁻¹ * ENNReal.ofReal R) *
            (k * (ENNReal.ofReal C * eLpNorm f q (volumeOn A))) := by ac_rfl
        _ = _ := by rw [hp, one_mul])

/-- Uniform scalar Neumann second-order bounds on every translation and
dilation of a round annular template. -/
theorem exists_coordinate_w1p_bound_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let A := roundAnnulus z (R*a) (R*b)
      ∀ (u : H1Function A) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
        (_ : MemLp f (ENNReal.ofReal p) (volumeOn A)), ∀ i : Fin d,
        ∃ D : W1pFunction A (ENNReal.ofReal p), D.toFun = (fun x => u.grad x i) ∧
          eLpNorm D.toFun (ENNReal.ofReal p) (volumeOn A) ≤
            ENNReal.ofReal C * ENNReal.ofReal R * eLpNorm f (ENNReal.ofReal p) (volumeOn A) ∧
          eLpNorm (fun x => vecEuclideanNorm (D.grad x)) (ENNReal.ofReal p) (volumeOn A) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn A) := by
  obtain ⟨C, hC, h⟩ := exists_coordinate_w1p_bound_on_roundAnnulus_zero hd ha hab hp
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hR]
  exact fun _ _ hu hf i => transport_second_order_bound h z hR hu hf i

/-- Uniform scalar Neumann second-order bounds on all round balls. -/
theorem exists_coordinate_w1p_bound_on_euclideanBall
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let A := euclideanBall z R
      ∀ (u : H1Function A) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
        (_ : MemLp f (ENNReal.ofReal p) (volumeOn A)), ∀ i : Fin d,
        ∃ D : W1pFunction A (ENNReal.ofReal p), D.toFun = (fun x => u.grad x i) ∧
          eLpNorm D.toFun (ENNReal.ofReal p) (volumeOn A) ≤
            ENNReal.ofReal C * ENNReal.ofReal R * eLpNorm f (ENNReal.ofReal p) (volumeOn A) ∧
          eLpNorm (fun x => vecEuclideanNorm (D.grad x)) (ENNReal.ofReal p) (volumeOn A) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn A) := by
  obtain ⟨C, hC, h⟩ := exists_coordinate_w1p_bound_on_unitBall hd hp
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [euclideanBall_eq_translateSet_smul_unit_of_pos z hR]
  exact fun _ _ hu hf i => transport_second_order_bound h z hR hu hf i

/-- On the scaled annulus, the potential itself lies in (W^{1,p}).
The same exponent for its weak coordinate derivatives is supplied by
`exists_coordinate_w1p_bound_on_scaled_roundAnnulus`. -/
theorem IsWeakSolution.value_memW1p_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p)
    (z : Vec d) {R : ℝ} (hR : 0 < R) :
    let A := roundAnnulus z (R*a) (R*b)
    ∀ {u : H1Function A} {f : Vec d → ℝ}, IsWeakSolution u f 0 →
      MemLp f (ENNReal.ofReal p) (volumeOn A) → MemW1p A (ENNReal.ofReal p) u.toFun := by
  dsimp only
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hR]
  intro u f hu hf
  obtain ⟨v, hV, _, hEq⟩ := hu.pullback_affine_with_value z hR
  have hz : (fun x => (0 : Vec d → Vec d) (R • x + z)) = 0 := by
    funext x
    exact (Pi.zero_apply (M := fun _ : Vec d => Vec d) (R • x + z))
  rw [hz] at hEq
  have hf' := ((memLp_comp_affine_iff z hR f).mpr hf).const_mul R
  obtain ⟨w, hw⟩ := hEq.value_memW1p_roundAnnulus_zero hd ha hab hp hf'
  refine ⟨(w.dilate hR).translate z, ?_⟩
  funext x
  rw [W1pFunction.translate_toFun, W1pFunction.dilate_toFun, hw, hV]
  change R * (R⁻¹ * u.toFun (R • (R⁻¹ • (x - z)) + z)) = u.toFun x
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel, ← mul_assoc,
    mul_inv_cancel₀ hR.ne', one_mul]

/-- On a round ball, the coordinate estimate also upgrades the potential
from (H^1) to (W^{1,p}). -/
theorem IsWeakSolution.value_memW1p_on_euclideanBall
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) (z : Vec d) {R : ℝ} (hR : 0 < R)
    {u : H1Function (euclideanBall z R)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (euclideanBall z R))) :
    MemW1p (euclideanBall z R) (ENNReal.ofReal p) u.toFun := by
  obtain ⟨_, _, h⟩ := exists_coordinate_w1p_bound_on_euclideanBall hd hp
  have hG : GradMemLpOn (euclideanBall z R) (ENNReal.ofReal p) u.grad := by
    intro i
    obtain ⟨v, hv, _, _⟩ := h z hR u hu hf i
    exact hv ▸ v.memLp
  let w := u.toW1pOfGradMemLp (by omega : 0 < d)
    (isOpenBoundedConvexDomain_euclideanBall z hR) (volume_euclideanBall_pos z hR) p hp hG
  exact ⟨w, H1Function.toW1pOfGradMemLp_toFun ..⟩

end IsotropicDrift.Foundations.Neumann
