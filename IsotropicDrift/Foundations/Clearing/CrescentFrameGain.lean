/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentFrame
public import IsotropicDrift.Foundations.Clearing.CrescentScalar

/-! # Scalar crescent gain in the physical frame

For `ss.current.lift#shell-neumann-bound` (Section 4 of an earlier version), apply the
perturbation estimate in the orthonormal frame and read back the
Euclidean gradient norm of the original physical Neumann solution.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

/-- The near-identity estimate uses the rotated row map. Consequently
the physical row map can have arbitrary Euclidean orientation. -/
theorem exists_eventually_scalar_gradient_bound_on_scaledPhysicalCrescent_in_frame
    (hd : 3 ≤ d) {s p : ℝ} (hs : 1 < s) (hp : 2 ≤ p)
    (hgain : 1 / s - 1 / p ≤ 1 / (d : ℝ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
        ∀ (e T : CoordEquiv d) (β : Vec d), a = ((e.symm.trans T).toContinuousLinearMap, β) →
          (∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) →
          (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) →
          (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) →
          vecEuclideanNorm β ≤ 3 → vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 →
          ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
            let U := scaledPhysicalCrescent z R T β I 2
            ∀ (u : H1Function U) {f : Vec d → ℝ}, IsWeakSolution u f 0 →
              MeanZeroOn U f → MemLpOn U (ENNReal.ofReal s) f →
              GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
                C * ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / s))) *
                  eLpNorm f (ENNReal.ofReal s) (volumeOn U) := by
  obtain ⟨C, hC, hlocal⟩ :=
    exists_eventually_scalar_gradient_bound_on_scaledPhysicalCrescent hd hs hp hgain
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlocal] with a ha e T β hab he hT hTinv hβ hsmall I z R hR U
  let S := e.symm.trans T
  let W := Set.image e U
  have hRot : W = scaledPhysicalCrescent (e z) R S β I 2 :=
    image_scaledPhysicalCrescent_of_euclideanNorm e T he β z R 2 I
  have hS (x : Vec d) : vecEuclideanNorm (S x) ≤ 3 * vecEuclideanNorm x := by
    change vecEuclideanNorm (T (e.symm x)) ≤ _
    simpa only [vecEuclideanNorm_symm_eq_of_euclideanNorm e he] using hT (e.symm x)
  have hSinv (x : Vec d) : vecEuclideanNorm (S.symm x) ≤ 3 * vecEuclideanNorm x := by
    change vecEuclideanNorm (e (T.symm x)) ≤ _
    rw [he]
    exact hTinv x
  have hSsmall : vecNormSq (S.symm β) ≤ (1 / 8 : ℝ) ^ 2 := by
    change vecNormSq (e (T.symm β)) ≤ _
    rw [← vecEuclideanNorm_sq, he, vecEuclideanNorm_sq]
    exact hsmall
  have hBound :
      ∀ (v : H1Function W) {g : Vec d → ℝ}, IsWeakSolution v g 0 →
        MeanZeroOn W g → MemLpOn W (ENNReal.ofReal s) g →
        GradMemLpOn W (ENNReal.ofReal p) v.grad ∧
          eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p) (volumeOn W) ≤
            C * ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / s))) *
              eLpNorm g (ENNReal.ofReal s) (volumeOn W) := by
    rw [hRot]
    exact ha S β hab hS hSinv hβ hSsmall I (e z) R hR
  intro u f hu hZero hf
  let v : H1Function W := u.compLinearEquiv e
  let g := fun x => f (e.symm x)
  have hSol : IsWeakSolution v g 0 := isWeakSolution_compLinearEquiv_of_euclideanNorm e he hu
  have hBack : Set.image e.symm W = U := by
    change Set.image e.symm (Set.image e U) = U
    rw [Set.image_image]
    exact (Set.image_congr (fun x _ => e.symm_apply_apply x)).trans (Set.image_id U)
  have hMeasure : MeasurePreserving e.symm (volumeOn W) (volumeOn U) := by
    rw [← hBack]
    exact measurePreserving_volumeOn_of_euclideanNorm e.symm
      (vecEuclideanNorm_symm_eq_of_euclideanNorm e he) W
  have hZero' : MeanZeroOn W g :=
    (hMeasure.integral_comp e.symm.toHomeomorph.measurableEmbedding f).trans hZero
  obtain ⟨hgrad, hnorm⟩ := hBound v hSol hZero' (hf.comp_measurePreserving hMeasure)
  have hNormGrad :
      eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p) (volumeOn W) =
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) :=
    eLpNorm_grad_compLinearEquiv_of_euclideanNorm e he u _
  have hNormF : eLpNorm g (ENNReal.ofReal s) (volumeOn W) = eLpNorm f (ENNReal.ofReal s) (volumeOn U) :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hMeasure
  have hMem : MemLp (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) := by
    change eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) < ∞
    rw [← hNormGrad]
    exact hgrad.memLp_vecEuclideanNorm.eLpNorm_lt_top
  refine ⟨fun i => hMem.of_le (u.gradMemL2 i).aestronglyMeasurable ?_, ?_⟩
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm _ _
  · rwa [hNormGrad, hNormF] at hnorm

end IsotropicDrift.Foundations.Clearing
