/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Harmonic
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolevSmooth
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Affine Taylor remainder

Section 12 of an earlier version subtracts the affine Taylor polynomial of the harmonic field on
each smaller cube. A uniform coordinate Hessian bound on the working convex
set supplies the remainder in Euclidean distance.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE Set

variable {d : ℕ}

private theorem norm_clm_le_of_basisValues_bound (L : Vec d →L[ℝ] ℝ) {M : ℝ}
    (h : ∀ i, ‖L (basisVec i)‖ ≤ M) : ‖L‖ ≤ (d : ℝ) * M := by
  calc
    _ ≤ ∑ i : Fin d, ‖L (basisVec i)‖ := norm_clm_le_sum_basisVec L
    _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- A uniform coordinate Hessian bound gives a quadratic affine Taylor
remainder along any segment in the domain. -/
theorem abs_affineTaylor_remainder_le_of_hessian_bound
    {U : Set (Vec d)} {f : Vec d → ℝ} {M : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hM : 0 ≤ M)
    (hH : ∀ z ∈ U, ∀ i j, |euclideanCoordSecondDeriv i j f z| ≤ M)
    {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    |f y - f x - vecDot (classicalGradient f x) (y - x)| ≤
      (d : ℝ) ^ 2 * M * vecEuclideanNorm (y - x) ^ 2 := by
  have hfd : ∀ z ∈ U, DifferentiableAt ℝ f z :=
    fun z hz => ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hcoord (i : Fin d) : ∀ z ∈ U, DifferentiableAt ℝ (euclideanCoordDeriv i f) z :=
    fun z hz => (((contDiffOn_euclideanCoordDeriv_of_open hU hf i) z hz
      ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hcoordLip (z : Vec d) (hz : z ∈ U) (i : Fin d) :
      ‖euclideanCoordDeriv i f z - euclideanCoordDeriv i f x‖ ≤
        (d : ℝ) * M * ‖z - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (hcoord i) _ hconv hx hz
    intro w hw
    apply norm_clm_le_of_basisValues_bound
    intro j
    simpa only [Real.norm_eq_abs, euclideanCoordSecondDeriv] using hH w hw i j
  let L := fderiv ℝ f x
  let g := fun z => f z - L (z - x)
  let S := segment ℝ x y
  have hSU : S ⊆ U := hconv.segment_subset hx hy
  have hfderiv (z : Vec d) (hz : z ∈ U) : HasFDerivAt g (fderiv ℝ f z - L) z := by
    have hL : HasFDerivAt (fun z : Vec d => L (z - x)) L z := by
      simpa only [map_sub] using (L.hasFDerivAt.sub_const (L x))
    exact (hfd z hz).hasFDerivAt.sub hL
  have hSdist (z : Vec d) (hz : z ∈ S) : ‖z - x‖ ≤ ‖y - x‖ := by
    change z ∈ segment ℝ x y at hz
    rw [segment_eq_image' ℝ x y] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hbound (z : Vec d) (hz : z ∈ S) :
      ‖fderiv ℝ g z‖ ≤ (d : ℝ) * ((d : ℝ) * M * ‖y - x‖) := by
    rw [(hfderiv z (hSU hz)).fderiv]
    apply norm_clm_le_of_basisValues_bound
    intro i
    exact (hcoordLip z (hSU hz) i).trans
      (mul_le_mul_of_nonneg_left (hSdist z hz) (by positivity))
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hfderiv z (hSU hz)).differentiableAt) hbound
    (convex_segment (𝕜 := ℝ) x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hsq : ‖y - x‖ ^ 2 ≤ vecEuclideanNorm (y - x) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_vecEuclideanNorm _) 2
  have he : g y - g x = f y - f x - vecDot (classicalGradient f x) (y - x) := by
    change f y - L (y - x) - (f x - L (x - x)) = _
    rw [sub_self, L.map_zero, sub_zero, show L (y - x) =
      vecDot (classicalGradient f x) (y - x) from
        fderiv_apply_eq_vecDot_classicalGradient f x (y - x)]
    ring
  rw [Real.norm_eq_abs, he] at hmv
  exact hmv.trans (calc
    _ = (d : ℝ) ^ 2 * M * ‖y - x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity))

end IsotropicDrift.Foundations.Scaling
