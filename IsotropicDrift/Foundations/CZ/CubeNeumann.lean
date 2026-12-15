/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeHessian
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.EuclideanNormalized
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge

/-! # Mean-zero Neumann Poisson regularity on arbitrary cubes

Section 7 of an earlier version. CoarseGraining's centered
cube estimate uses even reflection of the Poisson problem.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

local notation "Q₀" => Homogenization.originCube d 0
local notation "U₀" => Homogenization.openCubeSet Q₀

private theorem toFun_cast_h1 {U V : Set (Vec d)} (h : U = V)
    (u : Homogenization.H1Function U) (x : Vec d) :
    (h ▸ u : Homogenization.H1Function V).toFun x = u.toFun x := by
  subst V
  rfl

private theorem grad_cast_h1 {U V : Set (Vec d)} (h : U = V)
    (u : Homogenization.H1Function U) (x : Vec d) :
    (h ▸ u : Homogenization.H1Function V).grad x = u.grad x := by
  subst V
  rfl

private theorem cube_neumann_pullback (z : Vec d) {R : ℝ} (hR : 0 < R)
    {w : H1Function (Extension.openCube z (R / 2))} {F : Vec d → ℝ}
    (hwmean : (∫ x in Extension.openCube z (R / 2), w.toFun x) = 0)
    (hw : ∀ φ : H1Function (Extension.openCube z (R / 2)),
      (∫ x in Extension.openCube z (R / 2), vecDot (w.grad x) (φ.grad x)) =
        ∫ x in Extension.openCube z (R / 2), F x * φ.toFun x) :
    ∃ W : Homogenization.MeanZeroNeumannPoissonSolution Q₀ (fun x => R * F (R • x + z)),
      ∀ x : Vec d, W.w.toH1Function.grad x = w.grad (R • x + z) := by
  let U := Extension.openCube z (R / 2)
  let hU : U = Homogenization.translateSet z (R • U₀) := open_cube_eq_translate_dilate z hR
  let w' : Homogenization.H1Function (Homogenization.translateSet z (R • U₀)) :=
    hU ▸ h1ToCoarseGraining w
  let w₁ := Homogenization.H1Function.untranslate z w'
  let v : Homogenization.H1Function U₀ := w₁.undilateSet hR rfl
  have hv (x : Vec d) : v.grad x = w.grad (R • x + z) := by
    change (w₁.undilateSet hR rfl).grad x = _
    rw [Homogenization.H1Function.undilateSet_grad, Homogenization.H1Function.untranslate_grad]
    exact grad_cast_h1 hU (h1ToCoarseGraining w) _
  have hvval (x : Vec d) : v.toFun x = R⁻¹ * w.toFun (R • x + z) := by
    change (w₁.undilateSet hR rfl).toFun x = _
    rw [Homogenization.H1Function.undilateSet_toFun, Homogenization.H1Function.untranslate_toFun]
    exact congrArg (R⁻¹ * ·) (toFun_cast_h1 hU (h1ToCoarseGraining w) _)
  have hvmean : Homogenization.MeanZeroOn U₀ v.toFun := by
    change (∫ x in U₀, v.toFun x) = 0
    simp only [hvval, integral_const_mul, integral_comp_cube_affine z hR,
      normalizedVolumeOn, integral_smul_measure, hwmean, smul_zero, mul_zero]
  refine ⟨⟨⟨v, hvmean⟩, ?_⟩, hv⟩
  intro φ
  let φ₁ := Homogenization.H1Function.dilate hR φ.toH1Function
  let φ₂ : Homogenization.H1Function U := hU.symm ▸ φ₁.translate z
  let ψ : H1Function U :=
    ⟨φ₂.toFun, φ₂.grad, φ₂.memL2, φ₂.gradMemL2, φ₂.hasWeakGradient⟩
  have hψval (x : Vec d) : ψ.toFun (R • x + z) = R * φ.toH1Function.toFun x := by
    change φ₂.toFun (R • x + z) = _
    dsimp only [φ₂, φ₁]
    rw [toFun_cast_h1, Homogenization.H1Function.translate_toFun, Homogenization.H1Function.dilate_toFun,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hψgrad (x : Vec d) : ψ.grad (R • x + z) = φ.toH1Function.grad x := by
    change φ₂.grad (R • x + z) = _
    dsimp only [φ₂, φ₁]
    rw [grad_cast_h1, Homogenization.H1Function.translate_grad, Homogenization.H1Function.dilate_grad,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  let G : Vec d → ℝ := fun x => vecDot (w.grad x) (ψ.grad x)
  let f : Vec d → ℝ := fun x => F x * ψ.toFun x
  calc
    _ = ∫ x in U₀, G (R • x + z) := by
      simp only [G, hv, hψgrad]
      rfl
    _ = ∫ x, G x ∂normalizedVolumeOn U := integral_comp_cube_affine z hR _
    _ = ∫ x, f x ∂normalizedVolumeOn U := integral_normalized_volume_eq_of_setIntegral_eq (hw ψ)
    _ = ∫ x in U₀, f (R • x + z) := (integral_comp_cube_affine z hR _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change F (R • x + z) * ψ.toFun (R • x + z) =
        R * F (R • x + z) * φ.toH1Function.toFun x
      rw [hψval]
      ring

/-- A mean-zero weak Neumann solution with mean-zero (L^2) forcing on a
cube of any center and side has an (L^2) Hessian with a dimensional bound. -/
theorem exists_cube_neumann_hessian_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := Extension.openCube z (R / 2)
      ∀ (w : H1Function U) (F : Vec d → ℝ), MemLp F 2 (volumeOn U) →
      (∫ x in U, w.toFun x) = 0 → (∫ x in U, F x) = 0 →
      (∀ φ : H1Function U, (∫ x in U, vecDot (w.grad x) (φ.grad x)) =
        ∫ x in U, F x * φ.toFun x) →
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn U j (fun x => w.grad x i) (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) 2 (volumeOn U)) ∧
        eLpNorm (fun x => Homogenization.matrixFrobeniusMagnitude (H x))
          2 (normalizedVolumeOn U) ≤ ENNReal.ofReal C * eLpNorm F 2 (normalizedVolumeOn U) := by
  let C := Homogenization.originCubeNeumannW22CalderonZygmundConstant d
  have hC : 0 ≤ C := Homogenization.originCubeNeumannW22CalderonZygmundConstant_nonneg d
  refine ⟨C, hC, fun z {R} hR w F hF hwmean hFmean hw => ?_⟩
  let f : Vec d → ℝ := fun x => R * F (R • x + z)
  obtain ⟨hfm, hfn⟩ := cube_affine_poisson_datum z hR F hF
  have hfmCG : MemLp f 2 (Homogenization.normalizedCubeMeasure Q₀) := by
    rw [Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
    exact hfm
  have hfzero : Homogenization.cubeAverage Q₀ f = 0 := by
    rw [Homogenization.cubeAverage_eq_integral_normalizedCubeMeasure,
      Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
    change (∫ x in U₀, R * F (R • x + z)) = 0
    simp only [integral_const_mul, integral_comp_cube_affine z hR,
      normalizedVolumeOn, integral_smul_measure, hFmean, smul_zero, mul_zero]
  have hcenter : Homogenization.cubeFluctuation Q₀ f = f := by
    funext x
    rw [Homogenization.cubeFluctuation, hfzero, sub_zero]
  obtain ⟨W, hW⟩ := cube_neumann_pullback z hR hwmean hw
  let W' : Homogenization.MeanZeroNeumannPoissonSolution Q₀ (Homogenization.cubeFluctuation Q₀ f) :=
    hcenter.symm ▸ W
  obtain ⟨H, hH⟩ := Homogenization.originCubeNeumannW22CalderonZygmund_regularity_qTwo_apply
    d 0 f hfmCG W'
  have hv (x : Vec d) : W'.w.toH1Function.grad x = w.grad (R • x + z) := by
    change (hcenter.symm ▸ W :
      Homogenization.MeanZeroNeumannPoissonSolution Q₀ (Homogenization.cubeFluctuation Q₀ f)).w.toH1Function.grad x = _
    have aux {f₁ f₂ : Vec d → ℝ} (h : f₁ = f₂)
        (Z : Homogenization.MeanZeroNeumannPoissonSolution Q₀ f₁) :
        (h ▸ Z : Homogenization.MeanZeroNeumannPoissonSolution Q₀ f₂).w = Z.w := by
      subst f₂
      rfl
    rw [aux]
    exact hW x
  rw [H.frobeniusNormalizedL2_eq_frobeniusMagnitudeNormalizedLpNorm] at hH
  have hReal :
      (eLpNorm H.frobeniusMagnitude 2 (volumeOn U₀)).toReal ≤
        C * (eLpNorm f 2 (volumeOn U₀)).toReal := by
    simpa only [Homogenization.HasWeakHessianOn.frobeniusMagnitudeNormalizedLpNorm,
      Homogenization.centeredCubeNormalizedL2, Homogenization.BoundedMeasurableDomain.normalizedLpNorm,
      Homogenization.BoundedMeasurableDomain.normalizedLpFiniteENorm,
      Homogenization.BoundedMeasurableDomain.normalizedLpENorm,
      Homogenization.cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
      Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet, hcenter]
      using hH
  have hHm : MemLp H.frobeniusMagnitude 2 (volumeOn U₀) := by
    change MemLp H.frobeniusMagnitude 2 (Homogenization.volumeMeasureOn U₀)
    rw [← Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
    exact H.frobeniusMagnitude_memLp_normalizedCubeMeasure Q₀
  have hUnit := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal hHm.eLpNorm_ne_top, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal hfm.eLpNorm_ne_top] at hUnit
  have hFin : MemLp F 2 (normalizedVolumeOn (Extension.openCube z (R / 2))) := by
    exact hF.smul_measure (c := (volume (Extension.openCube z (R / 2)))⁻¹) (by
      rw [open_cube_eq_translate_dilate z hR, volume_translateSet_eq,
        volume_smul_set_of_nonneg hR.le, Homogenization.volume_openCubeSet_originCube_zero, mul_one]
      exact ENNReal.inv_ne_top.mpr (by positivity : ENNReal.ofReal (R ^ d) ≠ 0))
  have hn : eLpNorm f 2 (volumeOn U₀) =
      ENNReal.ofReal R * eLpNorm F 2 (normalizedVolumeOn (Extension.openCube z (R / 2))) := by
    have hh := congrArg ENNReal.ofReal hfn
    simpa only [ENNReal.ofReal_toReal hfm.eLpNorm_ne_top,
      ENNReal.ofReal_mul hR.le, ENNReal.ofReal_toReal hFin.eLpNorm_ne_top] using hh
  rw [hn, ← mul_assoc, ← ENNReal.ofReal_mul hC] at hUnit
  exact exists_cube_hessian_of_affine_pullback z hR hv H hUnit

end IsotropicDrift.Foundations.CZ
