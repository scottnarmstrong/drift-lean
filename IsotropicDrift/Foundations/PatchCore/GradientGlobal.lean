/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.CoverEstimate
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.PatchCore.Energy
import IsotropicDrift.Foundations.PatchCore.GradientLocal
import IsotropicDrift.Foundations.PatchCore.VolumeBound
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# The gradient estimate on the patch ball

Aggregation at Section 11: the local estimates of t.gradient on balls of radius
`0.03 R`, the weighted energy bound of Section 11 and the floor on `D` give a bound on
`‖1_{Qᶜ} ∇d_F‖_{L^{2d}(B_{1.65})}` by `‖F‖_{L^{2d}(D)}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift Truncation

variable {d : ℕ}

/-- The norm of a restricted field equals its norm on a larger set. -/
theorem patch_vecLpNorm_indicator {Z B : Set (Vec d)} (hZ : MeasurableSet Z) (hZB : Z ⊆ B)
    (q : ℝ≥0∞) (F : Vec d → Vec d) :
    vecLpNorm q B (vecIndicator Z F) = vecLpNorm q Z F := by
  classical
  have h : (fun x => vecEuclideanNorm (vecIndicator Z F x)) =
      Z.indicator (fun x => vecEuclideanNorm (F x)) := by
    funext x
    by_cases hx : x ∈ Z
    · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
    · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  unfold vecLpNorm
  rw [h, eLpNorm_indicator_eq_eLpNorm_restrict hZ, Measure.restrict_restrict hZ,
    inter_eq_left.mpr hZB]

/-- **The aggregated gradient estimate** at Section 11, in the plain norm. -/
theorem patch_gradient_global (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R → ∀ (A : Vec d → Mat d) (μ M lam : ℝ)
      (Z S Q : Set (Vec d)) (T : ℝ≥0∞) (F : Vec d → Vec d)
      (u : H10Function (eBall x (1.8 * R))),
      MeasurableSet Z → MeasurableSet S → MeasurableSet Q → Z ⊆ eBall x (1.01 * R) → 0 < μ →
      IsBoundedCoercive A (eBall x (1.8 * R)) μ M → 0 < lam →
      (∀ᵐ y ∂volume.restrict Z, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A y)) v)) →
      (∀ᵐ y ∂volume.restrict (eBall x (1.8 * R) \ S), OpNormLe (A y - 1) (1 / 8)) →
      VecMemLp (2 * d : ℕ) Z F →
      IsDirichletSolution (eBall x (1.8 * R)) A (vecIndicator Z F) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) u u.grad →
      (∀ (y : Vec d) (r : ℝ), 0 < r → eBall y (2 * r) ⊆ eBall x (1.8 * R) →
        vecAvgLpNorm (2 * d : ℕ) (eBall y r) (vecIndicator Qᶜ u.grad) ≤
          T * (vecAvgLpNorm 2 (eBall y (2 * r)) (vecIndicator Sᶜ u.grad) +
            avgLpNorm (2 * d : ℕ) (eBall y (2 * r)) (sourceSize A (vecIndicator Z F)))) →
      vecLpNorm (2 * d : ℕ) (eBall x (1.65 * R)) (vecIndicator Qᶜ u.grad) ≤
        ENNReal.ofReal (C * (Real.sqrt lam)⁻¹) * T * vecLpNorm (2 * d : ℕ) Z F := by
  classical
  obtain ⟨N, C₁, hC₁, hcov⟩ := patch_denormalize_cover d hd
  obtain ⟨C₂, hC₂, hvol⟩ := patch_volume_rpow_le d hd
  refine ⟨((N : ℝ) + 1) * (2 * C₁ * C₂ + 1), by positivity, ?_⟩
  intro x R hR A μ M lam Z S Q T F u hZ hS hQ hZB hμ hA hlam hfloor hnear hF hsol hloc
  have hBo : IsOpen (eBall x (1.8 * R)) := eBall_isOpen _ _
  have hBm : MeasurableSet (eBall x (1.8 * R)) := hBo.measurableSet
  have hZB' : Z ⊆ (eBall x (1.8 * R)) := hZB.trans (eBall_mono_radius _ (by linarith only [hR]))
  have hBfin : volume (eBall x (1.8 * R)) ≠ ⊤ := volume_eBall_ne_top x _
  let : IsFiniteMeasure (volume.restrict (eBall x (1.8 * R))) := isFiniteMeasure_restrict.mpr hBfin
  have hFfin : vecLpNorm (2 * d : ℕ) Z F ≠ ⊤ :=
    (RoughGradient.memLp_vecEuclideanNorm hF).eLpNorm_ne_top
  have hg : MemVectorL2On (eBall x (1.8 * R)) u.grad := u.toH1Function.gradMemL2
  have hgm : AEStronglyMeasurable u.grad (volume.restrict (eBall x (1.8 * R))) :=
    (aemeasurable_pi_iff.mpr fun i => (hg i).aemeasurable).aestronglyMeasurable
  have ham : AEMeasurable A (volume.restrict (eBall x (1.8 * R))) := by
    change AEMeasurable (fun y (i j : Fin d) => A y i j) (volume.restrict (eBall x (1.8 * R)))
    exact aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hA.meas i j).aemeasurable
  -- the weighted energy
  have hW : MemLp (fun y => formMagnitude (symmPart (A y)) (u.grad y)) 2 (volume.restrict (eBall x (1.8 * R))) :=
    memLp_formMagnitude hA.bound_nonneg ham hgm hg.memLp_vecEuclideanNorm
      (hA.bound.mono fun y hy => hy (u.grad y))
  have henergy := patch_dirichlet_weighted_energy hd hBfin hZ hZB' hμ hA hlam hfloor hF u hsol
  let B := eBall x (1.8 * R)
  let W : Vec d → ℝ := fun y => formMagnitude (symmPart (A y)) (u.grad y)
  let f : Vec d → ℝ := fun y => vecEuclideanNorm (vecIndicator Sᶜ u.grad y)
  let g : Vec d → ℝ := fun y => vecEuclideanNorm (vecIndicator Qᶜ u.grad y)
  let h : Vec d → ℝ := sourceSize A (vecIndicator Z F)
  have hgnorm : AEStronglyMeasurable (fun y => vecEuclideanNorm (u.grad y))
      (volume.restrict B) := hg.memLp_vecEuclideanNorm.aestronglyMeasurable
  have hnormm : ∀ T' : Set (Vec d), MeasurableSet T' →
      AEStronglyMeasurable (fun y => vecEuclideanNorm (vecIndicator T'ᶜ u.grad y))
        (volume.restrict B) := by
    intro T' hT'
    have he : (fun y => vecEuclideanNorm (vecIndicator T'ᶜ u.grad y)) =
        T'ᶜ.indicator (fun y => vecEuclideanNorm (u.grad y)) := by
      funext y
      by_cases hy : y ∈ T'ᶜ
      · rw [indicator_of_mem hy]; simp only [vecIndicator, ite_eq_left hy]
      · rw [indicator_of_notMem hy]
        simp only [vecIndicator, ite_eq_right hy, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [he]
    exact hgnorm.indicator hT'.compl
  have hgm' : AEStronglyMeasurable g (volume.restrict B) := hnormm Q hQ
  have hfm : AEStronglyMeasurable f (volume.restrict B) := hnormm S hS
  -- the gradient off `S` against the weighted gradient
  have hfW : ∀ᵐ y ∂volume.restrict B, ‖f y‖ ≤ ‖(2 : ℝ) * W y‖ := by
    have h1 : ∀ᵐ y ∂volume, y ∈ B \ S → OpNormLe (A y - 1) (1 / 8) :=
      (ae_restrict_iff' (hBm.diff hS)).mp hnear
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hBm] with y hy hyB
    have hWn : 0 ≤ W y := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (by positivity)]
    by_cases hyS : y ∈ S
    · simp only [vecIndicator, ite_eq_right (show y ∉ Sᶜ from fun h => h hyS),
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    · simp only [vecIndicator, ite_eq_left (show y ∈ Sᶜ from hyS)]
      exact patch_vecEuclideanNorm_le_formMagnitude (hy ⟨hyB, hyS⟩) _
  have hfE : eLpNorm f 2 (volume.restrict B) ≤
      ENNReal.ofReal (2 * ((Real.sqrt lam)⁻¹ * (vecLpNorm (2 * d : ℕ) Z F).toReal *
        (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d)))) := by
    calc eLpNorm f 2 (volume.restrict B) ≤ eLpNorm (fun y => (2 : ℝ) * W y) 2 (volume.restrict B) :=
          eLpNorm_mono_ae hfm hfW
      _ = ENNReal.ofReal 2 * eLpNorm W 2 (volume.restrict B) := by
          rw [show (fun y => (2 : ℝ) * W y) = (2 : ℝ) • W from rfl, eLpNorm_const_smul,
            Real.enorm_eq_ofReal (by norm_num)]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_toReal hW.eLpNorm_ne_top]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal henergy) _
  -- the source size
  have hFm : AEStronglyMeasurable F (volume.restrict Z) :=
    (aemeasurable_pi_iff.mpr fun i => (hF i).aemeasurable).aestronglyMeasurable
  have hP : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hF' : ∀ i, MemLp (fun y => F y i) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict Z) := by
    intro i
    rw [← hP]
    exact hF i
  have hG : MemLp (fun y => fluxMagnitude (A y) (F y)) (ENNReal.ofReal (2 * (d : ℝ)))
      (volume.restrict Z) :=
    memLp_fluxMagnitude hlam (ham.mono_measure (Measure.restrict_mono_set _ hZB')) hFm
      (RoughGradient.memLp_vecEuclideanNorm hF') hfloor
  have hhZ : h = Z.indicator (fun y => fluxMagnitude (A y) (F y)) := by
    funext y
    by_cases hy : y ∈ Z
    · rw [indicator_of_mem hy]
      simp only [h, sourceSize, vecIndicator, ite_eq_left hy, fluxMagnitude, formMagnitude]
    · rw [indicator_of_notMem hy]
      simp only [h, sourceSize, vecIndicator, ite_eq_right hy, vecDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Real.sqrt_zero]
  have hhm : AEStronglyMeasurable h (volume.restrict B) := by
    rw [hhZ]
    exact ((aestronglyMeasurable_indicator_iff hZ).mpr hG.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hhB : ∀ᵐ y ∂volume.restrict B,
      ‖h y‖ ≤ ‖(Real.sqrt lam)⁻¹ * vecEuclideanNorm (vecIndicator Z F y)‖ := by
    have h1 : ∀ᵐ y ∂volume, y ∈ Z → ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A y)) v) :=
      (ae_restrict_iff' hZ).mp hfloor
    filter_upwards [ae_restrict_of_ae h1] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ h y from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (vecEuclideanNorm_nonneg _))]
    by_cases hyZ : y ∈ Z
    · simp only [h, sourceSize, vecIndicator, ite_eq_left hyZ]
      exact fluxMagnitude_le hlam (hy hyZ) (F y)
    · simp only [h, sourceSize, vecIndicator, ite_eq_right hyZ, vecDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Real.sqrt_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero]
      exact le_rfl
  have hhE : eLpNorm h (2 * d : ℕ) (volume.restrict B) ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ * vecLpNorm (2 * d : ℕ) Z F := by
    calc eLpNorm h (2 * d : ℕ) (volume.restrict B) ≤
          eLpNorm (fun y => (Real.sqrt lam)⁻¹ * vecEuclideanNorm (vecIndicator Z F y))
            (2 * d : ℕ) (volume.restrict B) := eLpNorm_mono_ae hhm hhB
      _ = ENNReal.ofReal (Real.sqrt lam)⁻¹ * vecLpNorm (2 * d : ℕ) B (vecIndicator Z F) := by
          rw [show (fun y => (Real.sqrt lam)⁻¹ * vecEuclideanNorm (vecIndicator Z F y)) =
            (Real.sqrt lam)⁻¹ • (fun y => vecEuclideanNorm (vecIndicator Z F y)) from rfl,
            eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          rfl
      _ = _ := by rw [patch_vecLpNorm_indicator hZ hZB']
  -- the cover estimate
  have hcov' := hcov x R hR f g h T hgm' (fun y hy => hloc y (0.03 * R) (by positivity) hy)
  set a : ℝ := (Real.sqrt lam)⁻¹ with ha_def
  have ha0 : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set Fr : ℝ := (vecLpNorm (2 * d : ℕ) Z F).toReal with hFr
  have hFr0 : 0 ≤ Fr := ENNReal.toReal_nonneg
  have hFeq : ENNReal.ofReal Fr = vecLpNorm (2 * d : ℕ) Z F := ENNReal.ofReal_toReal hFfin
  obtain ⟨hVol⟩ : Nonempty (((volume Z).toReal) ^ (((d : ℝ) - 1) / (2 * d)) ≤
      C₂ * R ^ (((d : ℝ) - 1) / 2)) := ⟨hvol x R hR Z hZB⟩
  have hterm1 : ENNReal.ofReal (C₁ * R ^ (-((d : ℝ) - 1) / 2)) * eLpNorm f 2 (volume.restrict B) ≤
      ENNReal.ofReal (2 * C₁ * C₂ * a) * vecLpNorm (2 * d : ℕ) Z F := by
    calc _ ≤ ENNReal.ofReal (C₁ * R ^ (-((d : ℝ) - 1) / 2)) *
          ENNReal.ofReal (2 * (a * Fr * (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d)))) :=
          mul_le_mul_right hfE _
      _ = ENNReal.ofReal ((C₁ * R ^ (-((d : ℝ) - 1) / 2)) *
          (2 * (a * Fr * (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d))))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((2 * C₁ * C₂ * a) * Fr) := by
          apply ENNReal.ofReal_le_ofReal
          have hRR : R ^ (-((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2) = 1 := by
            rw [← Real.rpow_add hR]
            have : -((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) / 2 = 0 := by ring
            rw [this, Real.rpow_zero]
          have hRp : 0 < R ^ (-((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hR _
          calc (C₁ * R ^ (-((d : ℝ) - 1) / 2)) *
                (2 * (a * Fr * (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d)))) ≤
              (C₁ * R ^ (-((d : ℝ) - 1) / 2)) *
                (2 * (a * Fr * (C₂ * R ^ (((d : ℝ) - 1) / 2)))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_left hVol (mul_nonneg ha0 hFr0)
            _ = (2 * C₁ * C₂ * a) * Fr * (R ^ (-((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2)) := by
                ring
            _ = _ := by rw [hRR, mul_one]
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hFeq]
  have hX : ENNReal.ofReal (C₁ * R ^ (-((d : ℝ) - 1) / 2)) * eLpNorm f 2 (volume.restrict B) +
      eLpNorm h (2 * d : ℕ) (volume.restrict B) ≤
      ENNReal.ofReal ((2 * C₁ * C₂ + 1) * a) * vecLpNorm (2 * d : ℕ) Z F := by
    calc _ ≤ ENNReal.ofReal (2 * C₁ * C₂ * a) * vecLpNorm (2 * d : ℕ) Z F +
          ENNReal.ofReal a * vecLpNorm (2 * d : ℕ) Z F := add_le_add hterm1 hhE
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) ha0]
          congr 2
          ring
  have hN : ((N : ℝ≥0∞)) ≤ ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith only)
  calc vecLpNorm (2 * d : ℕ) (eBall x (1.65 * R)) (vecIndicator Qᶜ u.grad) =
        eLpNorm g (2 * d : ℕ) (volume.restrict (eBall x (1.65 * R))) := rfl
    _ ≤ (N : ℝ≥0∞) * T * (ENNReal.ofReal (C₁ * R ^ (-((d : ℝ) - 1) / 2)) *
          eLpNorm f 2 (volume.restrict B) + eLpNorm h (2 * d : ℕ) (volume.restrict B)) := hcov'
    _ ≤ ENNReal.ofReal ((N : ℝ) + 1) * T * (ENNReal.ofReal ((2 * C₁ * C₂ + 1) * a) *
          vecLpNorm (2 * d : ℕ) Z F) :=
        mul_le_mul' (mul_le_mul' hN le_rfl) hX
    _ = _ := by
        have hsplit : ENNReal.ofReal (((N : ℝ) + 1) * (2 * C₁ * C₂ + 1) * a) =
            ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal ((2 * C₁ * C₂ + 1) * a) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [hsplit]
        ring

end IsotropicDrift.Foundations.PatchCore
