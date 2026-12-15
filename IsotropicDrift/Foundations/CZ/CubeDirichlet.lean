/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeHessian
import Homogenization.Sobolev.Foundations.CubeDirichletH2.EuclideanNormalized
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge

/-! # Dirichlet Poisson regularity on arbitrary cubes

Section 7 of an earlier version, Section 16 of an earlier version
and Section 18 of an earlier version. The cube size and position are arbitrary.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

local notation "Q₀" => Homogenization.originCube d 0
local notation "U₀" => Homogenization.openCubeSet Q₀

private theorem inverse_dilate {R : ℝ} (hR : 0 < R) :
    R⁻¹ • (R • U₀) = U₀ := by
  rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

private theorem toFun_cast_h10 {U V : Set (Vec d)} (h : U = V)
    (u : Homogenization.H10Function U) (x : Vec d) :
    (h ▸ u : Homogenization.H10Function V).toH1Function.toFun x = u.toH1Function.toFun x := by
  subst V
  rfl

private theorem grad_cast_h10 {U V : Set (Vec d)} (h : U = V)
    (u : Homogenization.H10Function U) (x : Vec d) :
    (h ▸ u : Homogenization.H10Function V).toH1Function.grad x = u.toH1Function.grad x := by
  subst V
  rfl

private theorem cube_dirichlet_pullback (z : Vec d) {R : ℝ} (hR : 0 < R)
    {w : H10Function (Extension.openCube z (R / 2))} {F : Vec d → ℝ}
    (hw : ∀ φ : H10Function (Extension.openCube z (R / 2)),
      (∫ x in Extension.openCube z (R / 2), vecDot (w.grad x) (φ.grad x)) =
        ∫ x in Extension.openCube z (R / 2), F x * φ.toH1Function.toFun x) :
    ∃ v : Homogenization.H10Function U₀,
      (∀ x : Vec d, v.grad x = w.grad (R • x + z)) ∧
      Homogenization.CubeDirichletWeakPoissonProblem Q₀ v (fun x => R * F (R • x + z)) := by
  let U := Extension.openCube z (R / 2)
  let hU : U = Homogenization.translateSet z (R • U₀) := open_cube_eq_translate_dilate z hR
  let w' : Homogenization.H10Function (Homogenization.translateSet z (R • U₀)) :=
    hU ▸ h10ToCoarseGraining w
  let w₁ := Homogenization.H10Function.untranslate z w'
  let v : Homogenization.H10Function U₀ := R⁻¹ • w₁.unscale hR
  have hv (x : Vec d) : v.grad x = w.grad (R • x + z) := by
    change (R⁻¹ • (w₁.unscale hR).toH1Function).grad x = _
    simp only [Homogenization.H1Function.smul_grad, Homogenization.H10Function.unscale_toH1Function,
      Homogenization.H1Function.unscale_grad, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact grad_cast_h10 hU (h10ToCoarseGraining w) (R • x + z)
  refine ⟨v, hv, ?_⟩
  intro φ
  let φ₁ : Homogenization.H10Function (R⁻¹ • (R • U₀)) := (inverse_dilate (d := d) hR).symm ▸ φ
  let φ₂ : Homogenization.H10Function U :=
    hU.symm ▸ (R • φ₁.unscale (inv_pos.mpr hR)).translate z
  let ψ : H10Function U := {
    toH1Function :=
      { toFun := φ₂.toH1Function.toFun
        grad := φ₂.grad
        memL2 := φ₂.memL2
        gradMemL2 := φ₂.gradMemL2
        hasWeakGradient := φ₂.hasWeakGradient }
    approx := φ₂.approx
    approx_smooth := φ₂.approx_smooth
    approx_hasCompactSupport := φ₂.approx_hasCompactSupport
    approx_support_subset := φ₂.approx_support_subset
    tendsto_approx := φ₂.tendsto_approx
    tendsto_approx_grad := φ₂.tendsto_approx_grad }
  have hψval (x : Vec d) : ψ.toH1Function.toFun (R • x + z) = R * φ.toH1Function.toFun x := by
    change (hU.symm ▸ (R • φ₁.unscale (inv_pos.mpr hR)).translate z :
      Homogenization.H10Function U).toH1Function.toFun (R • x + z) = _
    rw [toFun_cast_h10, Homogenization.H10Function.translate_toH1Function,
      Homogenization.H1Function.translate_toFun, add_sub_cancel_right]
    change (R • (φ₁.unscale (inv_pos.mpr hR)).toH1Function).toFun (R • x) = _
    simp only [Homogenization.H1Function.smul_toFun, Homogenization.H10Function.unscale_toH1Function,
      Homogenization.H1Function.unscale_toFun, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    change R * (Homogenization.H10Function.toH1Function φ₁).toFun x = _
    rw [show φ₁.toH1Function.toFun x = φ.toH1Function.toFun x from toFun_cast_h10 _ φ x]
  have hψgrad (x : Vec d) : ψ.grad (R • x + z) = φ.grad x := by
    change (hU.symm ▸ (R • φ₁.unscale (inv_pos.mpr hR)).translate z :
      Homogenization.H10Function U).toH1Function.grad (R • x + z) = _
    rw [grad_cast_h10, Homogenization.H10Function.translate_toH1Function,
      Homogenization.H1Function.translate_grad, add_sub_cancel_right]
    change (R • (φ₁.unscale (inv_pos.mpr hR)).toH1Function).grad (R • x) = _
    simp only [Homogenization.H1Function.smul_grad, Homogenization.H10Function.unscale_toH1Function,
      Homogenization.H1Function.unscale_grad, smul_smul, mul_inv_cancel₀ hR.ne',
      inv_mul_cancel₀ hR.ne', one_smul]
    exact grad_cast_h10 _ φ x
  let G : Vec d → ℝ := fun x => vecDot (w.grad x) (ψ.grad x)
  let f : Vec d → ℝ := fun x => F x * ψ.toH1Function.toFun x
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
      rw [show f (R • x + z) = F (R • x + z) * (R * φ.toH1Function.toFun x) by
        dsimp only [f]
        rw [hψval]]
      ring

/-- A zero-trace weak solution of (-Delta w=F) on a cube of arbitrary
center and side has a weak (L^2) Hessian with a dimension-only estimate. -/
theorem exists_cube_dirichlet_hessian_bound [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := Extension.openCube z (R / 2)
      ∀ (w : H10Function U) (F : Vec d → ℝ), MemLp F 2 (volumeOn U) →
      (∀ φ : H10Function U,
        (∫ x in U, vecDot (w.grad x) (φ.grad x)) =
          ∫ x in U, F x * φ.toH1Function.toFun x) →
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn U j (fun x => w.grad x i) (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) 2 (volumeOn U)) ∧
        eLpNorm (fun x => Homogenization.matrixFrobeniusMagnitude (H x))
          2 (normalizedVolumeOn U) ≤ ENNReal.ofReal C * eLpNorm F 2 (normalizedVolumeOn U) := by
  let C := Homogenization.CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityVolumeL2ConstantExact d
  have hC : 0 ≤ C :=
    Homogenization.CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityVolumeL2ConstantExact_nonneg d
  refine ⟨C, hC, fun z {R} hR w F hF hw => ?_⟩
  let f : Vec d → ℝ := fun x => R * F (R • x + z)
  obtain ⟨hfm, hfn⟩ := cube_affine_poisson_datum z hR F hF
  have hfmCG : MemLp f 2 (Homogenization.normalizedCubeMeasure Q₀) := by
    rw [Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
    exact hfm
  obtain ⟨v, hv, hsol⟩ := cube_dirichlet_pullback z hR hw
  obtain ⟨H, hH⟩ :=
    Homogenization.CubeDirichletWeakPoissonProblem.exists_originCube_dirichlet_calderon_zygmund_regularity_q_two
      0 v f hfmCG hsol
  rw [H.frobeniusNormalizedL2_eq_frobeniusMagnitudeNormalizedLpNorm] at hH
  have hReal :
      (eLpNorm H.frobeniusMagnitude 2 (volumeOn U₀)).toReal ≤
        C * (eLpNorm f 2 (volumeOn U₀)).toReal := by
    simpa only [Homogenization.HasWeakHessianOn.frobeniusMagnitudeNormalizedLpNorm,
      Homogenization.BoundedMeasurableDomain.normalizedLpNorm,
      Homogenization.BoundedMeasurableDomain.normalizedLpFiniteENorm,
      Homogenization.BoundedMeasurableDomain.normalizedLpENorm,
      Homogenization.cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
      Homogenization.normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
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
