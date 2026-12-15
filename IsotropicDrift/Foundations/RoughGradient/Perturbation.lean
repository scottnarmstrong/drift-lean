/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.RoughGradient.Embedding
import PDEFoundation.Measure.BallVolume
import CZStatements.Identity

/-! # The perturbation step for equations with rough coefficients

The "Perturbation" step of the proof of Lemma `l.rough`(ii) (Section 6). The Riesz
transform and Riesz--Thorin argument of the paper is replaced by the perturbative
Calderon--Zygmund estimate on the unit ball (`PDE.exists_calderonZygmund_identity`), whose
smallness threshold `1 / (C P)` is uniform for `P ∈ [2, 2d]`.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ}

/-- Centered Euclidean balls increase with the radius. -/
theorem euclideanBall_zero_subset {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    euclideanBall (0 : Vec d) s ⊆ euclideanBall (0 : Vec d) t := fun _ hx =>
  lt_of_lt_of_le hx (pow_le_pow_left₀ hs hst 2)

/-- The perturbative Calderon--Zygmund estimate for `∫ a∇w · ∇φ = -∫ G · ∇φ` on the unit
ball, with one smallness threshold `δ` for all exponents `P ∈ [2, 2d]`. -/
theorem exists_memLp_grad_of_perturbation (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ P : ℝ, 2 ≤ P → P ≤ 2 * d → ∀ a : Vec d → Mat d,
        (∀ i j, AEStronglyMeasurable (fun x => a x i j) volume) →
        (∀ᵐ x ∂volume, IsMatrixPerturbationLE δ (a x) 1) →
        ∀ (w : H1Function (euclideanBall (0 : Vec d) 1)) (G : Vec d → Vec d),
          (∀ i, MemLp (fun x => G x i) (ENNReal.ofReal P)
            (volumeOn (euclideanBall (0 : Vec d) 1))) →
          (∀ φ : WeakTestFunction (euclideanBall (0 : Vec d) 1),
            ∫ x in euclideanBall (0 : Vec d) 1,
                vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) =
              -∫ x in euclideanBall (0 : Vec d) 1, vecDot (G x) (φ.grad x)) →
          ∀ i, MemLp (fun x => w.grad x i) (ENNReal.ofReal P)
            (volumeOn (euclideanBall (0 : Vec d) (1 / 2))) := by
  obtain ⟨C, hC1, hCZ⟩ := exists_calderonZygmund_identity d (by omega)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [h3]
  refine ⟨1 / (C * (2 * d)), by positivity, ?_, ?_⟩
  · refine one_div_le_one_div_of_le two_pos ?_
    calc (2 : ℝ) ≤ 1 * (2 * d) := by linarith only [h3]
      _ ≤ C * (2 * d) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  intro P hP2 hPd a ha hδ
  set W := euclideanBall (0 : Vec d) 1 with hW
  intro w G hG heq i
  have : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_volumeOn_euclideanBall _ zero_le_one
  have haW (i j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volumeOn W) :=
    (ha i j).restrict
  have hδW : ∀ᵐ x ∂volumeOn W, IsMatrixPerturbationLE
      (1 / (C * (2 * d))) (a x) 1 := ae_restrict_of_ae hδ
  have hP0 : 0 < P := lt_of_lt_of_le two_pos hP2
  have hpert : ∀ᵐ x ∂volumeOn W, IsMatrixPerturbationLE (1 / (C * P)) (a x) 1 := by
    filter_upwards [hδW] with x hx ξ
    refine (hx ξ).trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg ξ))
    exact one_div_le_one_div_of_le (mul_pos hC0 hP0) (mul_le_mul_of_nonneg_left hPd hC0.le)
  have hGm (i : Fin d) : AEStronglyMeasurable (fun x => G x i) (volumeOn W) :=
    (hG i).aestronglyMeasurable
  have hGnorm : MemLp (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal P) (volumeOn W) :=
    memLp_vecEuclideanNorm hG
  have hG2 (i : Fin d) : MemLp (fun x => G x i) 2 (volumeOn W) := by
    refine (hG i).mono_exponent ?_
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hP2
  have hsol : IsWeakDivergenceFormSolutionOn a W w (0 : Vec d → ℝ) G := by
    intro φ
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact integrableOn_vecDot_of_memVectorL2On
        (memLp_matVecMul_of_isMatrixPerturbationLE_one haW hδW w.gradMemL2)
        (fun i => φ.memLp_partialDeriv i 2)
    · simp only [Pi.zero_apply, zero_mul]
      exact integrableOn_zero
    · exact integrableOn_vecDot_of_memVectorL2On hG2 (fun i => φ.memLp_partialDeriv i 2)
    · simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
      exact heq φ
  obtain ⟨-, hgrad, -⟩ := hCZ P hP2 a (fun i j => (haW i j).aemeasurable) hpert w G hGm
    hGnorm hsol
  refine hgrad.mono ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hsub : euclideanBall (0 : Vec d) (1 / 2) ⊆ W :=
      euclideanBall_zero_subset (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    exact ((w.gradMemL2 i).mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact Real.abs_le_sqrt (sq_apply_le_vecNormSq (w.grad x) i)

end IsotropicDrift.Foundations.RoughGradient
