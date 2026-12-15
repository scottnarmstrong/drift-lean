/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Kernel
public import Homogenization.Geometry.SignedPermutation

/-!
# Covariance of the fixed-obstacle extension

The distance to the exterior and the radial kernel transform with the
geometry, and a volume-preserving change of variables transforms the
two integrals in the kernel formula (Section 8).
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Construction Extension
open Homogenization (IsSignedPermutationMatrix signedPermutationHomeomorph
  measurePreserving_matVecMul_signedPermutation)

variable {d : ℕ}

private theorem cutoff_eq_of_norm_eq {v w : Vec d}
    (h : vecEuclideanNorm v = vecEuclideanNorm w) : cutoff v = cutoff w := by
  have hsq : euclideanSqDist v 0 = euclideanSqDist w 0 := by
    simp only [euclideanSqDist, sub_zero, ← vecEuclideanNorm_sq, h]
  simp only [cutoff, exteriorCutoff, hsq]

private theorem exteriorDepth_image (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (E : Set (Vec d)) (x : Vec d) :
    exteriorDepth (e '' E) (e x) = exteriorDepth E x := by
  unfold exteriorDepth
  rw [image_image]
  simp_rw [he]

private theorem exteriorFill_image (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (hvol : MeasurePreserving e volume volume)
    (E : Set (Vec d)) (u : Vec d → ℝ) (x : Vec d) :
    exteriorFill (e '' E) cutoff (u ∘ e.symm) (e x) = exteriorFill E cutoff u x := by
  have hC : e x ∈ closure (e '' E) ↔ x ∈ closure E := by
    rw [← e.image_closure, e.injective.mem_set_image]
  have hweight (y : Vec d) :
      exteriorWeight (e '' E) cutoff (e x) (e y) = exteriorWeight E cutoff x y := by
    rw [exteriorWeight, exteriorWeight, exteriorDepth_image e he]
    apply cutoff_eq_of_norm_eq
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, he]
  by_cases hx : x ∈ closure E
  · simp only [exteriorFill, ite_eq_left hx, ite_eq_left (hC.mpr hx), Function.comp_apply, e.symm_apply_apply]
  · simp only [exteriorFill, ite_eq_right hx, ite_eq_right (hC.not.mpr hx), exteriorMass]
    rw [hvol.setIntegral_image_emb e.measurableEmbedding, hvol.setIntegral_image_emb e.measurableEmbedding]
    simp_rw [hweight, Function.comp_apply, e.symm_apply_apply]

private theorem obstacleSet_image (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (Bs : Set (Label d)) :
    obstacleSet ((fun β : Label d => (⟨e β.center, β.radius, β.generation⟩ : Label d)) '' Bs) =
      e '' obstacleSet Bs := by
  rw [obstacleSet, obstacleSet, e.image_closure]
  congr 1
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image]
  simp only [ballsSet, mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, hx⟩
    refine ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (e x - e β.center) < β.radius at hx
    change vecEuclideanNorm (x - β.center) < β.radius
    rwa [he] at hx
  · rintro ⟨β, hβ, hx⟩
    refine ⟨_, ⟨β, hβ, rfl⟩, ?_⟩
    change vecEuclideanNorm (e x - e β.center) < β.radius
    rw [he]
    exact hx

private theorem norm_matVecMul_signed {O : Mat d} (hO : IsSignedPermutationMatrix O)
    (x : Vec d) : vecEuclideanNorm (matVecMul O x) = vecEuclideanNorm x := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hO
  have hcoord (i : Fin d) : matVecMul O x (σ i) = s i * x i := by
    rw [matVecMul_apply, Finset.sum_eq_single i, hσ, ite_eq_left rfl]
    · intro j _ hji
      rw [hσ, ite_eq_right (fun h => hji (σ.injective h.symm)), zero_mul]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  simp only [vecEuclideanNorm, vecNormSq_eq_sum_sq]
  congr 1
  calc
    _ = ∑ i, (matVecMul O x (σ i)) ^ 2 := (Equiv.sum_comp σ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord]
      rcases hs i with h | h <;> simp only [h, one_mul, neg_one_mul, neg_sq]

/-- Covariance under all real translations and signed permutations, as
specified in Section 8. -/
theorem extend_covariant (Bs : Set (Label d)) (u : Vec d → ℝ)
    {O : Mat d} (hO : IsSignedPermutationMatrix O) (v x : Vec d) :
    extend ((fun β : Label d =>
      (⟨matVecMul O β.center + v, β.radius, β.generation⟩ : Label d)) '' Bs)
      (fun y => u (matVecMul O.transpose (y - v))) (matVecMul O x + v) = extend Bs u x := by
  let e := (signedPermutationHomeomorph O hO).trans (Homeomorph.addRight v)
  have he (y z : Vec d) : vecEuclideanNorm (e y - e z) = vecEuclideanNorm (y - z) := by
    change vecEuclideanNorm ((matVecMul O y + v) - (matVecMul O z + v)) = _
    rw [add_sub_add_right_eq_sub]
    have hs : matVecMul O y - matVecMul O z = matVecMul O (y - z) :=
      (Matrix.mulVec_sub O y z).symm
    rw [hs, norm_matVecMul_signed hO]
  have hv : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume v).comp (measurePreserving_matVecMul_signedPermutation hO)
  have hB := obstacleSet_image e he Bs
  unfold extend
  change exteriorFill
    (obstacleSet ((fun β : Label d => (⟨e β.center, β.radius, β.generation⟩ : Label d)) '' Bs))ᶜ
    cutoff (u ∘ e.symm) (e x) = _
  have hE : (e '' obstacleSet Bs)ᶜ = e '' (obstacleSet Bs)ᶜ :=
    (e.toEquiv.image_compl (obstacleSet Bs)).symm
  rw [hB, hE]
  exact exteriorFill_image e he hv _ _ _

end IsotropicDrift.Foundations.ExtensionCore

end
