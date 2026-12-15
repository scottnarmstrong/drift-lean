/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.HarmonicDerivativeBounds
public import PDEFoundation.Geometry.EuclideanBall.Interior

/-!
# Spatial increments of the harmonic comparison field

The paper, Section 10 of an earlier version.
The bound below estimates the middle increment between the two receiving
points using the gradient bound from the harmonic comparison.
-/

public section

open PDE Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem norm_clm_le_of_coordinate_bound {d : ℕ} (D : Vec d →L[ℝ] ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hD : ∀ i, |D (basisVec i)| ≤ B) :
    ‖D‖ ≤ (d : ℝ) * B := by
  apply D.opNorm_le_bound (by positivity)
  intro v
  have hv : v = ∑ i : Fin d, v i • basisVec i := (sum_smul_basisVec v).symm
  have hDv : D v = ∑ i : Fin d, v i * D (basisVec i) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hDv]
  calc
    _ ≤ ∑ i : Fin d, |v i * D (basisVec i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ‖v‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul _ (hD i) (abs_nonneg _) (norm_nonneg _)
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The middle term of the five-increment comparison has a quadratic
distance gain on the inner ball (Section 10 of an earlier version). The radius buffer lies entirely inside the domain of the
harmonic comparison and its gradient bound. -/
theorem exists_harmonic_gradient_increment_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : Vec d) {s M : ℝ}, 0 < s → 0 ≤ M →
      ∀ (g : Vec d → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall z (1.55 * s)) →
        (∀ y ∈ euclideanBall z (1.55 * s), euclideanCoordLaplacian g y = 0) →
        (∀ y ∈ euclideanBall z (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤ M) →
        ∀ x ∈ euclideanBall z s, ∀ y ∈ euclideanBall z s,
          vecNormSq (classicalGradient g x - classicalGradient g y) ≤
            C * (M / s) ^ 2 * vecNormSq (x - y) := by
  let A := harmonicKernelDerivConst d
  have hA : 0 ≤ A := harmonicKernelDerivConst_nonneg
  refine ⟨(d : ℝ) * ((d : ℝ) * 4 * A) ^ 2, by positivity, ?_⟩
  intro z s M hs hM g hsm hharm hgrad x hx y hy
  let B := euclideanBall z s
  let K : ℝ := (d : ℝ) * 4 * A * (M / s)
  have hK : 0 ≤ K := by positivity
  have hconv : Convex ℝ B := (isOpenBoundedConvexDomain_euclideanBall z hs).convex
  have hO := isOpen_euclideanBall z (1.55 * s)
  have hcont (i : Fin d) := contDiffOn_euclideanCoordDeriv_and_harmonic hO hsm hharm i
  have hdist (i : Fin d) :
      |euclideanCoordDeriv i g x - euclideanCoordDeriv i g y| ≤ K * vecEuclideanNorm (x - y) := by
    have hdiff (a : Vec d) (ha : a ∈ B) : DifferentiableAt ℝ (euclideanCoordDeriv i g) a :=
      (hcont i).1.differentiableOn (by simp) a
        (euclideanBall_mono hs.le (by linarith) ha) |>.differentiableAt
          (hO.mem_nhds (euclideanBall_mono hs.le (by linarith) ha))
    have hbound (a : Vec d) (ha : a ∈ B) : ‖fderiv ℝ (euclideanCoordDeriv i g) a‖ ≤ K := by
      have ha' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp ha
      have hsub (R : ℝ) (hR : 0 < R) (hbuffer : R ≤ 0.51 * s) :
          euclideanBall a R ⊆ euclideanBall z (1.51 * s) :=
        euclideanBall_subset_of_center_norm_add_le hR (by positivity) (by linarith only [ha', hbuffer])
      have hbig : euclideanBall a (s / 2) ⊆ euclideanBall z (1.55 * s) :=
        (hsub _ (by positivity) (by linarith)).trans (euclideanBall_mono (by positivity) (by linarith))
      have hh : ∀ w ∈ euclideanBall a (s / 4), |euclideanCoordDeriv i g w| ≤ M := by
        intro w hw
        have hnorm := sq_apply_le_vecNormSq (classicalGradient g w) i
        have hg := hgrad w (hsub _ (by positivity) (by linarith) hw)
        have hgs := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hg 2
        rw [vecEuclideanNorm_sq] at hgs
        have hcoord := (sq_le_sq₀ (abs_nonneg (classicalGradient g w i)) hM).mp
          ((sq_abs _).le.trans (hnorm.trans hgs))
        exact hcoord
      have hb : 0 ≤ 4 * A * (M / s) := by positivity
      have hcoords (j : Fin d) :
          |fderiv ℝ (euclideanCoordDeriv i g) a (basisVec j)| ≤ 4 * A * (M / s) := by
        have hj := abs_euclideanCoordDeriv_le_of_harmonicOn hd
          ((hcont i).1.mono hbig) (fun w hw => (hcont i).2 w (hbig hw))
          (by positivity : 0 < s / 4) (by linarith : s / 4 < s / 2) hh j
        change |euclideanCoordDeriv j (euclideanCoordDeriv i g) a| ≤ _
        convert hj using 1
        field_simp
        exact mul_comm _ _
      exact (norm_clm_le_of_coordinate_bound _ hb hcoords).trans_eq (by dsimp only [K]; ring)
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx
    rw [Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) hK)
  change _ ≤ (d : ℝ) * ((d : ℝ) * 4 * A) ^ 2 * (M / s) ^ 2 * vecNormSq (x - y)
  rw [show (d : ℝ) * ((d : ℝ) * 4 * A) ^ 2 * (M / s) ^ 2 * vecNormSq (x - y) =
    (d : ℝ) * (K * vecEuclideanNorm (x - y)) ^ 2 by
      rw [mul_pow K, vecEuclideanNorm_sq]
      dsimp only [K]
      ring]
  have hsum : (d : ℝ) * (K * vecEuclideanNorm (x - y)) ^ 2 =
      ∑ _ : Fin d, (K * vecEuclideanNorm (x - y)) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [vecNormSq_eq_sum_sq, hsum]
  apply Finset.sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hdist i) 2
  rw [sq_abs] at hh
  exact hh

end IsotropicDrift.Foundations.ContractionClaim
