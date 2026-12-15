/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeAffine
public import PDEFoundation.PDE.DirichletGradientConvergence
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-! # The lower-order energy term in the cube estimates

Section 7 of an earlier version and Section 16 of an earlier version
use the Hessian estimate together with a side-length-scaled gradient bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

private theorem cube_eq_axis_cube (z : Vec d) (R : ℝ) :
    Extension.openCube z (R / 2) =
      Homogenization.axisCube (fun i => z i - R / 2) R := by
  unfold Extension.openCube Homogenization.Box Homogenization.axisCube
  congr 1
  funext i
  congr 1
  ring

private theorem grad_norm_le_of_energy_and_poincare {U : Set (Vec d)} {K : ℝ}
    (u : H1Function U) {F : Vec d → ℝ} (hF : MemLp F 2 (volumeOn U))
    (hK : 0 ≤ K)
    (hP : (eLpNorm u.toFun 2 (volumeOn U)).toReal ≤
      K * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal)
    (hE : (∫ x in U, vecDot (u.grad x) (u.grad x)) = ∫ x in U, F x * u.toFun x) :
    (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal ≤
      K * (eLpNorm F 2 (volumeOn U)).toReal := by
  let G := (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal
  let L := (eLpNorm F 2 (volumeOn U)).toReal
  have hgrad : G ^ 2 = ∫ x in U, vecDot (u.grad x) (u.grad x) := by
    change G ^ 2 = ∫ x in U, vecNormSq (u.grad x)
    rw [setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp u.gradMemL2,
      GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hP' : eLpNorm u.toFun (ENNReal.ofReal 2) (volumeOn U) ≤ ENNReal.ofReal (K * G) := by
    have h := ENNReal.ofReal_le_ofReal hP
    simpa only [ENNReal.ofReal_toReal u.memL2.eLpNorm_ne_top, ENNReal.ofReal_ofNat] using h
  have hbound := NewtonGreen.abs_integral_mul_le_of_eLpNorm hconj
    (by simpa only [ENNReal.ofReal_ofNat] using hF) hP'
    (mul_nonneg hK (show 0 ≤ G from ENNReal.toReal_nonneg))
  have hG : G ^ 2 ≤ (K * L) * G := by
    rw [hgrad, hE]
    apply (le_abs_self _).trans
    calc
      _ = |∫ x in U, u.toFun x * F x| := by simp only [mul_comm]
      _ ≤ (K * G) * L := by simpa only [ENNReal.ofReal_ofNat, L] using hbound
      _ = _ := by ring
  change G ≤ K * L
  have hnonneg : 0 ≤ G := ENNReal.toReal_nonneg
  rcases hnonneg.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hK ENNReal.toReal_nonneg
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hG) h

/-- The (L^2) norm of the gradient of a cube Dirichlet Poisson solution
is bounded by the side length times the (L^2) norm of the datum. -/
theorem exists_cube_dirichlet_gradient_energy_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := Extension.openCube z (R / 2)
      ∀ (u : H10Function U) (F : Vec d → ℝ), MemLp F 2 (volumeOn U) →
      ((∫ x in U, vecDot (u.grad x) (u.grad x)) = ∫ x in U, F x * u.toH1Function.toFun x) →
      (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal ≤
        C * R * (eLpNorm F 2 (volumeOn U)).toReal := by
  let C := Homogenization.unitDirichletPoincareConst d
  have hC : 0 ≤ C := Homogenization.unitDirichletPoincareConst_nonneg d
  refine ⟨C * d, by positivity, fun z {R} hR u F hF hE => ?_⟩
  let U := Extension.openCube z (R / 2)
  let lo : Vec d := fun i => z i - R / 2
  have hgeom : U = Homogenization.axisCube lo R := cube_eq_axis_cube z R
  let w : Homogenization.H10Function (Homogenization.axisCube lo R) :=
    hgeom ▸ h10ToCoarseGraining u
  have hP := Homogenization.scaled_dirichlet_poincare lo hR w
  have hP' : (eLpNorm u.toH1Function.toFun 2 (volumeOn U)).toReal ≤
      C * R * ∑ i : Fin d, (eLpNorm (fun x => u.grad x i) 2 (volumeOn U)).toReal := by
    have he {V : Set (Vec d)} (h : U = V) :
        (eLpNorm (h ▸ h10ToCoarseGraining u : Homogenization.H10Function V).toH1Function.toFun
          2 (Homogenization.volumeMeasureOn V)).toReal =
          (eLpNorm u.toH1Function.toFun 2 (volumeOn U)).toReal ∧
        ∀ i, (eLpNorm (fun x => (h ▸ h10ToCoarseGraining u : Homogenization.H10Function V).grad x i)
          2 (Homogenization.volumeMeasureOn V)).toReal =
          (eLpNorm (fun x => u.grad x i) 2 (volumeOn U)).toReal := by
      subst V
      exact ⟨rfl, fun _ => rfl⟩
    rw [(he hgeom).1] at hP
    simp only [(he hgeom).2, w] at hP
    exact hP
  refine grad_norm_le_of_energy_and_poincare u.toH1Function hF (by positivity : 0 ≤ C * d * R)
    (hP'.trans ?_) hE
  have hmono (i : Fin d) : (eLpNorm (fun x => u.grad x i) 2 (volumeOn U)).toReal ≤
      (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal := by
    apply ENNReal.toReal_mono u.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top
    refine eLpNorm_mono_real (u.gradMemL2 i).aestronglyMeasurable (fun x => ?_)
    simpa only [Real.norm_eq_abs] using
      abs_apply_le_vecEuclideanNorm (u.grad x) i
  calc
    _ ≤ C * R * ∑ _ : Fin d, (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmono i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end IsotropicDrift.Foundations.CZ
