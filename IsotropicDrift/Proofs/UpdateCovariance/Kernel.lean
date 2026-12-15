/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Motion
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv

/-!
# The compact kernel `Γ_S` and the mollifier under a motion (Section 11)

Both kernels are invariant under signed permutations, so convolutions against them commute with
`x ↦ O x + z`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-- The linear part of the motion, as a motion. -/
def linear : UpdCovMotion d := ⟨g.O, 0, g.signed⟩

theorem linear_T (x : Vec d) : g.linear.T x = matVecMul g.O x := by
  rw [g.linear.T_eq_add]
  change matVecMul g.O x + latticePoint (0 : Fin d → ℤ) = matVecMul g.O x
  have h : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    exact Int.cast_zero
  rw [h, add_zero]

theorem integral_comp_linear (f : Vec d → ℝ) : (∫ x, f x) = ∫ y, f (matVecMul g.O y) := by
  rw [g.linear.integral_comp f]
  simp only [g.linear_T]

theorem newtonKernel_O (x : Vec d) : newtonKernel d (matVecMul g.O x) = newtonKernel d x := by
  unfold newtonKernel
  rw [g.norm_O]

theorem mollifierScaled_O {Φ : Vec d → ℝ}
    (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y → Φ x = Φ y) (S : ℝ)
    (x : Vec d) : mollifierScaled Φ S (matVecMul g.O x) = mollifierScaled Φ S x := by
  unfold mollifierScaled
  refine congrArg _ (hΦ _ _ ?_)
  rw [← g.matVecMul_O_smul, g.norm_O]

variable (kit : Kit d)
  (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y → kit.mollifier x = kit.mollifier y)

include hΦ in
theorem gammaS_O (S : ℝ) (x : Vec d) : gammaS kit S (matVecMul g.O x) = gammaS kit S x := by
  unfold gammaS
  rw [g.newtonKernel_O, g.integral_comp_linear]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  dsimp only
  rw [← g.matVecMul_O_sub, g.newtonKernel_O, g.mollifierScaled_O hΦ]

include hΦ in
/-- `∇Γ_S (O x) = O ∇Γ_S (x)`. -/
theorem dGammaS_O (S : ℝ) (x : Vec d) :
    dGammaS kit S (matVecMul g.O x) = matVecMul g.O (dGammaS kit S x) := by
  let e := (Foundations.orthoEquiv g.O g.transpose_mul).symm
  have he (y : Vec d) : e y = matVecMul g.O y := rfl
  have hcomp : (gammaS kit S) ∘ (e : Vec d → Vec d) = gammaS kit S := by
    funext y
    change gammaS kit S (e y) = _
    rw [he, g.gammaS_O kit hΦ]
  have hf := e.comp_right_fderiv (f := gammaS kit S) (x := x)
  rw [hcomp] at hf
  funext k
  obtain ⟨i, rfl⟩ := g.perm.surjective k
  rw [g.coord_O]
  have h : dGammaS kit S x i =
      g.sgn i * dGammaS kit S (matVecMul g.O x) (g.perm i) := by
    change fderiv ℝ (gammaS kit S) x (basisVec i) = _
    rw [hf]
    change fderiv ℝ (gammaS kit S) (matVecMul g.O x) (matVecMul g.O (basisVec i)) = _
    rw [g.O_basisVec, map_smul, smul_eq_mul]
    rfl
  rw [h, ← mul_assoc, g.sgn_mul_self, one_mul]

include hΦ in
theorem dGammaS_T_sub (S : ℝ) (x y : Vec d) (k : Fin d) :
    dGammaS kit S (g.T x - g.T y) (g.perm k) = g.sgn k * dGammaS kit S (x - y) k := by
  rw [g.T_sub, g.dGammaS_O kit hΦ, g.coord_O]

include hΦ in
/-- The convolution against `∂_kΓ_S` of a moved scalar. -/
theorem integral_dGammaS_move (S : ℝ) {f f' : Vec d → ℝ} {c : ℝ}
    (hf : ∀ᵐ y ∂(volume : Measure (Vec d)), f' (g.T y) = c * f y) (x : Vec d) (k : Fin d) :
    (∫ y, dGammaS kit S (g.T x - y) (g.perm k) * f' y) =
      (g.sgn k * c) * ∫ y, dGammaS kit S (x - y) k * f y := by
  rw [g.integral_comp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf] with y hy
  rw [g.dGammaS_T_sub kit hΦ, hy]
  ring

include hΦ in
/-- The convolution against `Φ_S` of a moved scalar. -/
theorem integral_mollifier_move (S : ℝ) {f f' : Vec d → ℝ} {c : ℝ}
    (hf : ∀ᵐ y ∂(volume : Measure (Vec d)), f' (g.T y) = c * f y) (x : Vec d) :
    (∫ y, mollifierScaled kit.mollifier S (g.T x - y) * f' y) =
      c * ∫ y, mollifierScaled kit.mollifier S (x - y) * f y := by
  rw [g.integral_comp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf] with y hy
  rw [g.T_sub, g.mollifierScaled_O hΦ, hy]
  ring

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
