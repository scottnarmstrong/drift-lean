/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient

/-! # Second derivatives of the regular part of the ball Green function

The Kelvin image has second evaluation derivatives of size `R^{-d}` for poles in
a strictly interior ball, and they are the weak derivatives of the image part of
the Green derivative.
-/

public section

open MeasureTheory Set Filter Topology

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

private theorem contDiffAt_imageDeriv (c : Vec d) {R : ℝ} (hR : 0 < R) (i : Fin d)
    {x p : Vec d} (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanBall c R) :
    ContDiffAt ℝ 1 (fun z : Vec d × Vec d => ballGreenImageDeriv c R i z.1 z.2) (x, p) := by
  have h := contDiffAt_ballGreenImage_of_mem hR hx hp
  exact ((h.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiffAt_const)

/-- The second evaluation derivative of the regular part of the Green kernel. -/
@[expose] noncomputable def imageSecond (c : Vec d) (R : ℝ) (i j : Fin d)
    (z : Vec d × Vec d) : ℝ :=
  fderiv ℝ (fun w : Vec d × Vec d => ballGreenImageDeriv c R i w.1 w.2) z (basisVec j, 0)

/-- The second derivative of the regular part is of size `R^{-d}` for interior poles. -/
theorem abs_imageSecond_le (d : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x p : Vec d) {R : ℝ}, 0 < R → x ∈ euclideanClosedBall c R →
      p ∈ euclideanBall c R → p ∈ euclideanClosedBall c (θ * R) → ∀ i j : Fin d,
      |imageSecond c R i j (x, p)| ≤ C * R ^ (-(d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := norm_iteratedFDeriv_ballGreenImage_le d 2 hθ₀ hθ₁
  refine ⟨C, hC, fun c x p {R} hR hx hpb hp i j => ?_⟩
  let F : Vec d × Vec d → ℝ := fun z => ballGreenImage c R z.1 z.2
  have hF : ContDiffAt ℝ (⊤ : ℕ∞) F (x, p) := contDiffAt_ballGreenImage_of_mem hR hx hpb
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (x, p) :=
    (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have heq : imageSecond c R i j (x, p) =
      fderiv ℝ (fderiv ℝ F) (x, p) (basisVec j, 0) (basisVec i, 0) := by
    unfold imageSecond
    change fderiv ℝ (fun w => fderiv ℝ F w (basisVec i, 0)) (x, p) (basisVec j, 0) = _
    rw [fderiv_clm_apply hdF (differentiableAt_const _)]
    simp
  have hb : ‖((basisVec i, 0) : Vec d × Vec d)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero]
    refine max_le (le_of_eq ?_) zero_le_one
    rw [basisVec, Pi.norm_single, norm_one]
  have hb' : ‖((basisVec j, 0) : Vec d × Vec d)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero]
    refine max_le (le_of_eq ?_) zero_le_one
    rw [basisVec, Pi.norm_single, norm_one]
  have hnorm : ‖fderiv ℝ (fderiv ℝ F) (x, p)‖ = ‖iteratedFDeriv ℝ 2 F (x, p)‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ F), norm_iteratedFDeriv_fderiv]
  have hn := h c x p hR hx hp
  rw [show (2 : ℝ) - (d : ℝ) - ((2 : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring] at hn
  rw [heq, ← Real.norm_eq_abs]
  refine le_trans ?_ hn
  change _ ≤ ‖iteratedFDeriv ℝ 2 F (x, p)‖
  rw [← hnorm]
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ F) (x, p) (basisVec j, 0)‖ * ‖((basisVec i, 0) :
          Vec d × Vec d)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ F) (x, p)‖ * 1) * 1 :=
        mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))) hb (norm_nonneg _)
          (by positivity)
    _ = _ := by rw [mul_one, mul_one]

/-- Integration by parts against a test function for the regular part of the Green
derivative. -/
theorem integral_imageDeriv_mul_coordDeriv {c p : Vec d} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ euclideanBall c R) (i j : Fin d) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ euclideanBall c R) :
    (∫ x, ballGreenImageDeriv c R i x p * fderiv ℝ ψ x (basisVec j)) =
      -∫ x, imageSecond c R i j (x, p) * ψ x := by
  let m : Vec d → ℝ := fun x => ballGreenImageDeriv c R i x p
  have hmem : ∀ x ∈ tsupport ψ, x ∈ euclideanClosedBall c R := by
    intro x hx
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hψs hx)).le
  have hm : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 m x := fun x hx =>
    (contDiffAt_imageDeriv c hR i (hmem x hx) hp).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hmder : ∀ x ∈ tsupport ψ, fderiv ℝ m x (basisVec j) = imageSecond c R i j (x, p) := by
    intro x hx
    have h := ((contDiffAt_imageDeriv c hR i (hmem x hx) hp).differentiableAt
      one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
    change fderiv ℝ ((fun z : Vec d × Vec d => ballGreenImageDeriv c R i z.1 z.2) ∘
      fun y => (y, p)) x (basisVec j) = _
    rw [h.fderiv]
    rfl
  let g : Vec d → ℝ := fun x => m x * ψ x
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact (hm x hx).mul (hψ.of_le (by simp)).contDiffAt
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    change m y * ψ y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hgc : HasCompactSupport g := hψc.mul_left
  have hDg (x : Vec d) : fderiv ℝ g x (basisVec j) =
      m x * fderiv ℝ ψ x (basisVec j) + imageSecond c R i j (x, p) * ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · change fderiv ℝ (fun y => m y * ψ y) x (basisVec j) = _
      rw [fderiv_fun_mul ((hm x hx).differentiableAt one_ne_zero)
        (hψ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hmder x hx]
      ring
    have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h1 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have h2 : fderiv ℝ g x = 0 := by
      refine fderiv_of_notMem_tsupport ℝ fun h => hx ?_
      exact (tsupport_mul_subset_right (f := m) (g := ψ)) h
    rw [h0, h1, h2]
    simp
  have hDgc : Continuous (fun x => fderiv ℝ g x (basisVec j)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hzero : (∫ x, fderiv ℝ g x (basisVec j)) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Vec d => (1 : ℝ)) (g := g) (v := basisVec j)
      (by simp)
      (by
        simp only [one_mul]
        exact hDgc.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ _))
      (by
        simp only [one_mul]
        exact hg.continuous.integrable_of_hasCompactSupport hgc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
    simpa using h
  have hI1 : Integrable (fun x => m x * fderiv ℝ ψ x (basisVec j)) := by
    have hc : Continuous (fun x => m x * fderiv ℝ ψ x (basisVec j)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      by_cases hx : x ∈ tsupport ψ
      · exact (hm x hx).continuousAt.mul
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      rw [fderiv_of_notMem_tsupport ℝ hy]
      simp
    exact hc.integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ _).mul_left
  have hI2 : Integrable (fun x => imageSecond c R i j (x, p) * ψ x) := by
    have h : Integrable (fun x => fderiv ℝ g x (basisVec j) -
        m x * fderiv ℝ ψ x (basisVec j)) :=
      (hDgc.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ _)).sub hI1
    refine h.congr (Eventually.of_forall fun x => ?_)
    change fderiv ℝ g x (basisVec j) - _ = _
    rw [hDg]
    ring
  simp_rw [hDg] at hzero
  rw [integral_add hI1 hI2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end IsotropicDrift.Foundations.NewtonForms
