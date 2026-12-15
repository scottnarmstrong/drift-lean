/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.PDE.HarmonicDerivativeBounds
import PDEFoundation.PDE.HarmonicMeanValueLocal
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient

/-! # Weak gradient and Hessian of the harmonic comparison -/

public section

open PDE Filter Set MeasureTheory

namespace IsotropicDrift.Construction

open GoodLambda (eBall_eq_roundBall eBall_subset_of_norm_add_le)
open Foundations.HarnackCore (isOpen_eBall eBall_mono_radius)

variable {d : ℕ}

private theorem opNormLe_of_entries {A : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    OpNormLe A ((d : ℝ) * ((d : ℝ) * M)) := by
  intro v
  have hw (i : Fin d) : |matVecMul A v i| ≤ (d : ℝ) * (M * vecEuclideanNorm v) := by
    rw [matVecMul_apply]
    calc
      _ ≤ ∑ j : Fin d, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, M * vecEuclideanNorm v := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hA i j) (abs_apply_le_vecEuclideanNorm _ _)
          (abs_nonneg _) hM
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∑ i : Fin d, |matVecMul A v i| := vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ _ : Fin d, (d : ℝ) * (M * vecEuclideanNorm v) := Finset.sum_le_sum fun i _ => hw i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring

/-- Smooth harmonic functions have classical weak gradients, and an
interior Hessian bound follows from the supremum bound on those gradients. -/
theorem harmonic_derivatives_on_ball (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s →
      ∀ (g : Vec d → ℝ) {M : ℝ}, 0 ≤ M →
      (let W := eBall x (1.55 * s); ContDiffOn ℝ (⊤ : ℕ∞) g W) →
      (∀ y ∈ eBall x (1.55 * s), euclideanCoordLaplacian g y = 0) →
      (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤ M) →
      let W := eBall x (1.55 * s)
      AEStronglyMeasurable (classicalGradient g) (volume.restrict W) ∧
        LocallyIntegrableOn (classicalGradient g) W volume ∧
        HasWeakGradientOn W g (classicalGradient g) ∧
        ∀ y ∈ eBall x s, OpNormLe (fun i j => euclideanCoordSecondDeriv i j g y) (C * s⁻¹ * M) := by
  have hK := harmonicKernelDerivConst_nonneg (d := d)
  let C := (d : ℝ) * ((d : ℝ) * (4 * harmonicKernelDerivConst d)) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x s hs g M hM hg hh hgrad
  let W := eBall x (1.55 * s)
  have hW : IsOpen W := isOpen_eBall x (by positivity)
  have hder (i : Fin d) := contDiffOn_euclideanCoordDeriv_and_harmonic hW hg hh i
  have hc : ContinuousOn (classicalGradient g) W :=
    continuousOn_pi.mpr fun i => (hder i).1.continuousOn
  refine ⟨hc.aestronglyMeasurable hW.measurableSet,
    hc.locallyIntegrableOn hW.measurableSet,
    HasWeakGradientOn.of_contDiffOn hW (hg.of_le (by simp)), ?_⟩
  intro y hy
  have hT : 0 < s / 2 := by positivity
  have hS : 0 < s / 4 := by positivity
  have hsub : euclideanBall y (s / 2) ⊆ eBall x (1.51 * s) := by
    rw [← eBall_eq_roundBall y hT]
    exact eBall_subset_of_norm_add_le (by
      change vecEuclideanNorm (y - x) < s at hy
      linarith only [hy, hs])
  have hw := hsub.trans (eBall_mono_radius x (by linarith only [hs]) :
    eBall x (1.51 * s) ⊆ W)
  have hbounds (i j : Fin d) :
      |euclideanCoordSecondDeriv i j g y| ≤ (harmonicKernelDerivConst d / (s / 4)) * M := by
    apply abs_euclideanCoordDeriv_le_of_harmonicOn hd ((hder i).1.mono hw)
      (fun z hz => (hder i).2 z (hw hz)) hS (by linarith only [hs]) _ j
    intro z hz
    exact (abs_apply_le_vecEuclideanNorm (classicalGradient g z) i).trans
      (hgrad z (hsub ((euclideanBall_mono hS.le (by linarith only [hs])) hz)))
  intro v
  apply (opNormLe_of_entries (mul_nonneg (div_nonneg hK hS.le) hM) hbounds v).trans
  apply mul_le_mul_of_nonneg_right _ (vecEuclideanNorm_nonneg _)
  have he : harmonicKernelDerivConst d / (s / 4) =
      4 * harmonicKernelDerivConst d * s⁻¹ := by field_simp
  rw [he, show (d : ℝ) * ((d : ℝ) * (4 * harmonicKernelDerivConst d * s⁻¹ * M)) =
      ((d : ℝ) * ((d : ℝ) * (4 * harmonicKernelDerivConst d))) * (s⁻¹ * M) by ring, mul_assoc C]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (inv_nonneg.mpr hs.le) hM)

end IsotropicDrift.Construction

end
