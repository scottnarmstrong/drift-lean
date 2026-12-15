/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.BallGreen
public import PDEFoundation.Analysis.Newtonian.Potential.KernelLipschitz
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Evaluation gradients of the Dirichlet Green kernel

The Newton and regular parts give the kernel decomposition and derivative
bounds in the Green function estimates, Section 9 of an earlier version.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

local notation "Pair" => Vec d × Vec d

/-- The evaluation-coordinate derivative of the regular part of the Green kernel. -/
def ballGreenImageDeriv (c : Vec d) (R : ℝ) (i : Fin d) (x p : Vec d) : ℝ :=
  fderiv ℝ (fun z : Pair => ballGreenImage c R z.1 z.2) (x, p) (basisVec i, 0)

/-- A representative of the evaluation-coordinate derivative of the Green kernel. -/
def ballGreenDeriv (c : Vec d) (R : ℝ) (i : Fin d) (x p : Vec d) : ℝ :=
  -newtonKernel (x - p) i - ballGreenImageDeriv c R i x p

private theorem positive_kelvin {c x p : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanClosedBall c (θ * R)) :
    0 < kelvinDenominator R (x - c) (p - c) :=
  (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ₁) hR)).trans_le
    (kelvinDenominator_lower hR hθ₁.le
      ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx)
      ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ₀ hR.le)).mp hp))

private theorem hasFDerivAt_prod_const (x p : Vec d) :
    HasFDerivAt (fun t : Vec d => (t, p))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod (0 : Vec d →L[ℝ] Vec d)) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)

private theorem norm_basisVec_pair_le (i : Fin d) : ‖((basisVec i, 0) : Pair)‖ ≤ 1 := by
  simp only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : i = j <;> simp [basisVec, h, eq_comm]

/-- Joint smoothness of the image at a closed-ball evaluation point and an interior pole. -/
theorem contDiffAt_ballGreenImage_of_mem {c x p : Vec d} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanBall c R) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pair => ballGreenImage c R z.1 z.2) (x, p) := by
  let θ := vecEuclideanNorm (p - c) / R
  have hθ₀ : 0 ≤ θ := div_nonneg (vecEuclideanNorm_nonneg _) hR.le
  have hθ₁ : θ < 1 := (div_lt_iff₀ hR).2 (by
    simpa only [one_mul] using (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hp)
  have hp' : p ∈ euclideanClosedBall c (θ * R) := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ₀ hR.le)]
    simp [θ, hR.ne']
  exact contDiffAt_ballGreenImage c x p R (positive_kelvin hR hθ₀ hθ₁ hx hp')

/-- The image derivative is the ordinary coordinate derivative of the image column. -/
theorem euclideanCoordDeriv_ballGreenImage {c x p : Vec d} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanBall c R)
    (i : Fin d) :
    euclideanCoordDeriv i (fun y => ballGreenImage c R y p) x = ballGreenImageDeriv c R i x p := by
  have hi := (contDiffAt_ballGreenImage_of_mem hR hx hp).differentiableAt (by simp)
  have hf := hi.hasFDerivAt.comp x (hasFDerivAt_prod_const x p)
  simpa [euclideanCoordDeriv, ballGreenImageDeriv, Function.comp_def] using
    congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hf.fderiv

/-- Off the pole, the evaluation derivative is the Newton gradient minus the smooth
image derivative. The identity holds even on the evaluation boundary. -/
theorem euclideanCoordDeriv_ballGreen (hd : 3 ≤ d) {c x p : Vec d} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanBall c R)
    (hxp : x ≠ p) (i : Fin d) :
    euclideanCoordDeriv i (fun y => ballGreen c R y p) x = ballGreenDeriv c R i x p := by
  have hi := (contDiffAt_ballGreenImage_of_mem hR hx hp).differentiableAt (by simp)
  have hi' := hi.hasFDerivAt.comp x (hasFDerivAt_prod_const x p)
  have hf := (hasFDerivAt_fundamental hd (sub_ne_zero.mpr hxp)).comp x
    ((hasFDerivAt_id x).sub_const p)
  have h := hf.sub hi'
  change HasFDerivAt (fun y => ballGreen c R y p) _ x at h
  rw [euclideanCoordDeriv, h.fderiv]
  simp [ballGreenDeriv, ballGreenImageDeriv]

/-- The regular part of each evaluation derivative is Borel measurable in the pole. -/
theorem measurable_ballGreenImageDeriv (c x : Vec d) (R : ℝ) (i : Fin d) :
    Measurable (ballGreenImageDeriv c R i x) := by
  exact (measurable_fderiv_apply_const ℝ _ (basisVec i, 0)).comp
    (measurable_const.prodMk measurable_id)

/-- The image part of the Green gradient is uniformly bounded at scale `R^(1-d)`
when the pole stays in the chosen interior fraction of the ball. -/
theorem abs_ballGreenImageDeriv_le (d : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x p : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → p ∈ euclideanClosedBall c (θ * R) → ∀ i : Fin d,
      |ballGreenImageDeriv c R i x p| ≤ C * R ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := norm_iteratedFDeriv_ballGreenImage_le d 1 hθ₀ hθ₁
  refine ⟨C, hC, fun c x p R hR hx hp i => ?_⟩
  have hb := h c x p hR hx hp
  rw [norm_iteratedFDeriv_one] at hb
  have he : 2 - (d : ℝ) - ((1 : ℕ) : ℝ) = 1 - (d : ℝ) := by push_cast; ring
  rw [he] at hb
  let D := fderiv ℝ (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) (x, p)
  calc
    |ballGreenImageDeriv c R i x p| = ‖D (basisVec i, 0)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D‖ * ‖((basisVec i, 0) : Vec d × Vec d)‖ := D.le_opNorm _
    _ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_pair_le (d := d) i)
    _ ≤ _ := hb

/-- The image part of the Green gradient is Lipschitz at scale `R^(-d)` in both variables.
The right hand side uses the larger of the two Euclidean displacements. -/
theorem abs_ballGreenImageDeriv_sub_le (d : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x x' p p' : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → x' ∈ euclideanClosedBall c R →
      p ∈ euclideanClosedBall c (θ * R) → p' ∈ euclideanClosedBall c (θ * R) → ∀ i : Fin d,
      |ballGreenImageDeriv c R i x' p' - ballGreenImageDeriv c R i x p| ≤
        C * R ^ (-(d : ℝ)) * max (vecEuclideanNorm (x' - x)) (vecEuclideanNorm (p' - p)) := by
  obtain ⟨C, hC, h⟩ := norm_iteratedFDeriv_ballGreenImage_le d 2 hθ₀ hθ₁
  refine ⟨C, hC, fun c x x' p p' R hR hx hx' hp hp' i => ?_⟩
  let K := (euclideanClosedBall c R) ×ˢ (euclideanClosedBall c (θ * R))
  let f : Vec d × Vec d → ℝ := fun z => ballGreenImage c R z.1 z.2
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (fderiv ℝ f) z := by
    intro z hz
    have hc := contDiffAt_ballGreenImage c z.1 z.2 R
      (positive_kelvin hR hθ₀ hθ₁ hz.1 hz.2)
    exact (hc.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast le_top)).differentiableAt (by simp)
  have hb : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C * R ^ (-(d : ℝ)) := by
    intro z hz
    rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
    have he : 2 - (d : ℝ) - (((1 + 1 : ℕ)) : ℝ) = -(d : ℝ) := by push_cast; ring
    rw [← he]
    exact h c z.1 z.2 hR hz.1 hz.2
  have hc : Convex ℝ K := (convex_euclideanClosedBall c R).prod
    (convex_euclideanClosedBall c (θ * R))
  have hM := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hb hc
    (show (x, p) ∈ K from ⟨hx, hp⟩) (show (x', p') ∈ K from ⟨hx', hp'⟩)
  let D := fderiv ℝ f (x', p') - fderiv ℝ f (x, p)
  calc
    |ballGreenImageDeriv c R i x' p' - ballGreenImageDeriv c R i x p| =
        ‖D (basisVec i, 0)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D‖ * ‖((basisVec i, 0) : Vec d × Vec d)‖ := D.le_opNorm _
    _ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_pair_le (d := d) i)
    _ ≤ _ := hM.trans (mul_le_mul_of_nonneg_left
      (max_le_max (norm_le_vecEuclideanNorm _) (norm_le_vecEuclideanNorm _)) (by positivity))

private theorem evaluation_pole_distance_le {c x p : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanClosedBall c (θ * R)) :
    vecEuclideanNorm (x - p) ≤ 2 * R := by
  have h := vecEuclideanNorm_add_le (x - c) (c - p)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c p] at h
  have h₁ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
  have h₂ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ₀ hR.le)).mp hp
  have hθ := mul_le_mul_of_nonneg_right hθ₁ hR.le
  linarith

private theorem scaled_radius_rpow_le {r R a : ℝ} (hr : 0 < r) (h : r ≤ 2 * R) (ha : a ≤ 0) :
    R ^ a ≤ (2 : ℝ) ^ (-a) * r ^ a := by
  calc
    _ ≤ (r / 2) ^ a := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) ha
    _ = _ := by
      rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]

/-- Away from the pole, a Green gradient component is bounded by the Newtonian
profile (C |x-p|^{1-d}) when the pole stays in the interior fraction. -/
theorem abs_ballGreenDeriv_le (d : ℕ) (hd : 2 ≤ d) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x p : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → p ∈ euclideanClosedBall c (θ * R) → x ≠ p → ∀ i : Fin d,
      |ballGreenDeriv c R i x p| ≤ C * vecEuclideanNorm (x - p) ^ (1 - (d : ℝ)) := by
  obtain ⟨Ci, hCi, hi⟩ := abs_ballGreenImageDeriv_le d hθ₀ hθ₁
  refine ⟨newtonConst d + Ci * (2 : ℝ) ^ (-(1 - (d : ℝ))), by positivity [newtonConst_nonneg (d := d)],
    fun c x p R hR hx hp hxp i => ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hdist := evaluation_pole_distance_le hR hθ₀ hθ₁.le hx hp
  have h₁ := (abs_apply_le_vecEuclideanNorm (newtonKernel (x - p)) i).trans
    (vecEuclideanNorm_newtonKernel_le (x - p))
  have h₂ := (hi c x p hR hx hp i).trans
    (mul_le_mul_of_nonneg_left (scaled_radius_rpow_le hr hdist (by linarith : 1 - (d : ℝ) ≤ 0)) hCi)
  unfold ballGreenDeriv
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- Off the pole the change of a Green gradient component under a small pole displacement
is bounded by the displacement times (C |x-p|^{-d}). This gives the separated-cell
interpolation estimate in Section 9 of an earlier version. -/
theorem abs_ballGreenDeriv_sub_pole_le (d : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x p p' : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → p ∈ euclideanClosedBall c (θ * R) →
      p' ∈ euclideanClosedBall c (θ * R) → x ≠ p →
      2 * vecEuclideanNorm (p' - p) ≤ vecEuclideanNorm (x - p) → ∀ i : Fin d,
      |ballGreenDeriv c R i x p' - ballGreenDeriv c R i x p| ≤
        C * vecEuclideanNorm (p' - p) * vecEuclideanNorm (x - p) ^ (-(d : ℝ)) := by
  obtain ⟨Ci, hCi, hi⟩ := abs_ballGreenImageDeriv_sub_le d hθ₀ hθ₁
  let A := newtonConst d * (1 + 2 * (d : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity [newtonConst_nonneg (d := d)]
  refine ⟨(A + Ci) * (2 : ℝ) ^ d, by positivity, fun c x p p' R hR hx hp hp' hxp hd i => ?_⟩
  have hr := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hdist := evaluation_pole_distance_le hR hθ₀ hθ₁.le hx hp
  let δ := vecEuclideanNorm (p' - p)
  have hδ : 0 ≤ δ := vecEuclideanNorm_nonneg _
  have h₁ := abs_newtonKernel_apply_sub_le i hr hd
  rw [show (x - p) - (p' - p) = x - p' by abel, ← Real.rpow_neg_natCast,
    Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, Real.rpow_natCast] at h₁
  have h₂ := hi c x x p p' hR hx hx hp hp' i
  have hz : vecEuclideanNorm (0 : Vec d) = 0 := by simp [vecEuclideanNorm, vecNormSq, vecDot]
  rw [sub_self, hz, max_eq_right hδ] at h₂
  have hR' := scaled_radius_rpow_le hr hdist (neg_nonpos.mpr (Nat.cast_nonneg d))
  rw [neg_neg, Real.rpow_natCast] at hR'
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' hCi) hδ)
  let n := newtonKernel (x - p') i - newtonKernel (x - p) i
  let v := ballGreenImageDeriv c R i x p' - ballGreenImageDeriv c R i x p
  have he : ballGreenDeriv c R i x p' - ballGreenDeriv c R i x p = -n - v := by
    dsimp [ballGreenDeriv, n, v]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ _ := add_le_add h₁ h₂'
    _ = _ := by change A * δ * (_ * _) + _ = _; ring

end

end IsotropicDrift.Foundations.NewtonGreen
