/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Distribution
public import IsotropicDrift.Foundations.NewtonGreen.KernelLp

/-! # Dirichlet Green function on a round ball

Sections 8 and 9. The regular part is written using the polynomial
Kelvin denominator, which stays smooth as the pole passes through the center.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

/-- Squared Kelvin denominator for a ball of radius `R` centered at zero. -/
def kelvinDenominator (R : ℝ) (u v : Vec d) : ℝ :=
  R ^ 2 - 2 * vecDot u v + vecNormSq u * vecNormSq v / R ^ 2

private theorem vecNormSq_sub_expand (u v : Vec d) :
    vecNormSq (u - v) = vecNormSq u - 2 * vecDot u v + vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_smul_right (a : ℝ) (u v : Vec d) :
    vecDot u (a • v) = a * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- On the boundary the Kelvin denominator equals the squared distance to the pole. -/
theorem kelvinDenominator_eq_sqdist_on_sphere {R : ℝ} (hR : 0 < R) {u v : Vec d}
    (hu : vecNormSq u = R ^ 2) : kelvinDenominator R u v = vecNormSq (u - v) := by
  rw [kelvinDenominator, vecNormSq_sub_expand, hu]
  field_simp

/-- The Kelvin denominator has a positive lower bound when the pole stays a fixed
fraction of the radius away from the boundary. -/
theorem kelvinDenominator_lower {R θ : ℝ} (hR : 0 < R) (hθ : θ ≤ 1)
    {u v : Vec d} (hu : vecEuclideanNorm u ≤ R) (hv : vecEuclideanNorm v ≤ θ * R) :
    ((1 - θ) * R) ^ 2 ≤ kelvinDenominator R u v := by
  have hdot := (le_abs_self (vecDot u v)).trans (abs_vecDot_le_vecEuclideanNorm_mul u v)
  set a := vecEuclideanNorm u
  set b := vecEuclideanNorm v
  have ha : 0 ≤ a := vecEuclideanNorm_nonneg u
  have hb : 0 ≤ b := vecEuclideanNorm_nonneg v
  have hab : a * b ≤ θ * R ^ 2 := calc
    _ ≤ R * b := mul_le_mul_of_nonneg_right hu hb
    _ ≤ R * (θ * R) := mul_le_mul_of_nonneg_left hv hR.le
    _ = _ := by ring
  have ht : (1 - θ) * R ≤ R - a * b / R := by
    have hdiv : a * b / R ≤ θ * R := (div_le_iff₀ hR).2 (by nlinarith)
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ) hR.le) ht 2
  have hexp : (R - a * b / R) ^ 2 = R ^ 2 - 2 * (a * b) + a ^ 2 * b ^ 2 / R ^ 2 := by
    field_simp
    ring
  rw [hexp] at hsq
  unfold kelvinDenominator
  rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq]
  change _ ≤ R ^ 2 - 2 * vecDot u v + a ^ 2 * b ^ 2 / R ^ 2
  linarith

/-- The Kelvin image for a pole at `p` in the ball of center `c` and radius `R`. -/
def ballGreenImage (c : Vec d) (R : ℝ) (x p : Vec d) : ℝ :=
  (newtonConst d / ((d : ℝ) - 2)) *
    kelvinDenominator R (x - c) (p - c) ^ (1 - (d : ℝ) / 2)

/-- The Dirichlet Green kernel for the negative Laplacian in a ball,
with first argument the evaluation point and second argument the pole. -/
def ballGreen (c : Vec d) (R : ℝ) (x p : Vec d) : ℝ :=
  fundamental (x - p) - ballGreenImage c R x p

/-- The classical Kelvin image of a noncentral pole. -/
def kelvinPole (c : Vec d) (R : ℝ) (p : Vec d) : Vec d :=
  c + (R ^ 2 / vecNormSq (p - c)) • (p - c)

private theorem kelvinDenominator_eq_image_sq {R : ℝ} (hR : 0 < R) {u v : Vec d}
    (hv : v ≠ 0) :
    kelvinDenominator R u v =
      (vecNormSq v / R ^ 2) * vecNormSq (u - (R ^ 2 / vecNormSq v) • v) := by
  have hsq : vecNormSq v ≠ 0 := fun h => hv (vecNormSq_eq_zero h)
  rw [kelvinDenominator, vecNormSq_sub_expand, dot_smul_right, vecNormSq_smul]
  field_simp
  ring

/-- The regular part is a scalar multiple of a Newton kernel centered at the
Kelvin pole when the original pole is noncentral. -/
theorem ballGreenImage_eq_kelvin {c x p : Vec d} {R : ℝ} (hR : 0 < R) (hp : p ≠ c) :
    ballGreenImage c R x p =
      (vecNormSq (p - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) *
        fundamental (x - kelvinPole c R p) := by
  rw [ballGreenImage, kelvinDenominator_eq_image_sq hR (sub_ne_zero.mpr hp),
    Real.mul_rpow (div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)) (vecNormSq_nonneg _)]
  have hsub : x - c - (R ^ 2 / vecNormSq (p - c)) • (p - c) = x - kelvinPole c R p := by
    unfold kelvinPole
    abel
  rw [hsub, fundamental]
  ring

/-- The regular part at the central pole is constant in the evaluation variable. -/
theorem ballGreenImage_center (c x : Vec d) (R : ℝ) :
    ballGreenImage c R x c =
      (newtonConst d / ((d : ℝ) - 2)) * (R ^ 2) ^ (1 - (d : ℝ) / 2) := by
  simp [ballGreenImage, kelvinDenominator, vecNormSq, vecDot]

/-- Inversion sends a noncentral interior pole to the exterior of the closed ball. -/
theorem kelvinPole_notMem_closedBall {c p : Vec d} {R : ℝ} (hR : 0 < R) (hp : p ≠ c)
    (hpb : p ∈ euclideanBall c R) : kelvinPole c R p ∉ euclideanClosedBall c R := by
  have hnorm : 0 < vecEuclideanNorm (p - c) := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hlt := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hpb
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
  rw [kelvinPole, add_sub_cancel_left, vecEuclideanNorm_smul, ← vecEuclideanNorm_sq,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  intro h
  have hn : vecEuclideanNorm (p - c) ≠ 0 := hnorm.ne'
  rw [show R ^ 2 / vecEuclideanNorm (p - c) ^ 2 * vecEuclideanNorm (p - c) =
    R ^ 2 / vecEuclideanNorm (p - c) by field_simp] at h
  have hh := (div_le_iff₀ hnorm).1 h
  nlinarith

/-- The explicit Green kernel vanishes on the boundary of its ball. -/
theorem ballGreen_eq_zero_on_sphere (c p x : Vec d) {R : ℝ} (hR : 0 < R)
    (hx : x ∈ euclideanSphere c R) :
    ballGreen c R x p = 0 := by
  have hxs : vecNormSq (x - c) = R ^ 2 := hx
  have hsub : x - c - (p - c) = x - p := by abel
  rw [ballGreen, ballGreenImage, kelvinDenominator_eq_sqdist_on_sphere hR hxs, hsub, fundamental,
    sub_self]

/-- The Green kernel is symmetric in evaluation point and pole. -/
theorem ballGreen_comm (c : Vec d) (R : ℝ) (x p : Vec d) :
    ballGreen c R x p = ballGreen c R p x := by
  simp only [ballGreen, fundamental, vecNormSq_sub_comm (x := x) (y := p)]
  have hh : kelvinDenominator R (x - c) (p - c) = kelvinDenominator R (p - c) (x - c) := by
    simp only [kelvinDenominator, vecDot_comm (x - c) (p - c), mul_comm (vecNormSq (x - c))]
  rw [ballGreenImage, ballGreenImage, hh]

private theorem integral_image_neg_laplacian {c p : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ euclideanBall c R) (hp : p ∈ euclideanBall c R) :
    (∫ x, ballGreenImage c R x p * (-euclideanCoordLaplacian f x)) = 0 := by
  by_cases hpc : p = c
  · subst p
    simp_rw [ballGreenImage_center c _ R, mul_neg, integral_neg]
    rw [integral_laplacian_pair contDiff_const hf hfc]
    simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, show ∀ i : Fin d,
      euclideanCoordDeriv i (fun _ : Vec d => newtonConst d / ((d : ℝ) - 2) *
        (R ^ 2) ^ (1 - (d : ℝ) / 2)) = 0 from fun i => by ext y; simp [euclideanCoordDeriv]]
  · simp_rw [ballGreenImage_eq_kelvin hR hpc, mul_assoc]
    rw [integral_const_mul]
    have heq (x : Vec d) :
        fundamental (x - kelvinPole c R p) = fundamental (kelvinPole c R p - x) := by
      simp only [fundamental, vecNormSq_sub_comm (x := x) (y := kelvinPole c R p)]
    simp_rw [heq]
    rw [integral_fundamental_neg_laplacian hd hf hfc]
    have hext := kelvinPole_notMem_closedBall hR hpc hp
    have hz : f (kelvinPole c R p) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hfs hmem)
      exact hext ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mpr h.le)
    rw [hz, mul_zero]

private theorem integrable_image_neg_laplacian {c p : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    Integrable (fun x => ballGreenImage c R x p * (-euclideanCoordLaplacian f x)) := by
  by_cases hpc : p = c
  · subst p
    simp_rw [ballGreenImage_center c _ R]
    exact ((continuous_neg_laplacian hf).integrable_of_hasCompactSupport
      (hasCompactSupport_neg_laplacian hfc)).const_mul _
  · simp_rw [ballGreenImage_eq_kelvin hR hpc, mul_assoc]
    have h := integrable_fundamentalPotential_integrand hd (continuous_neg_laplacian hf)
      (hasCompactSupport_neg_laplacian hfc) (kelvinPole c R p)
    simp only [fundamental, vecNormSq_sub_comm (x := kelvinPole c R p)] at h
    exact h.const_mul _

/-- The Dirichlet Green kernel solves the negative Laplace equation with a Dirac mass
at an arbitrary interior pole, tested against functions compactly supported in the ball. -/
theorem integral_ballGreen_neg_laplacian {c p : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    (hp : p ∈ euclideanBall c R) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ euclideanBall c R) :
    (∫ x, ballGreen c R x p * (-euclideanCoordLaplacian f x)) = f p := by
  have hi := integrable_fundamentalPotential_integrand hd (continuous_neg_laplacian hf)
    (hasCompactSupport_neg_laplacian hfc) p
  have heq (x : Vec d) : fundamental (x - p) = fundamental (p - x) := by
    simp only [fundamental, vecNormSq_sub_comm (x := x) (y := p)]
  simp only [ballGreen, heq, sub_mul]
  rw [integral_sub hi (integrable_image_neg_laplacian hd hR hf hfc),
    integral_fundamental_neg_laplacian hd hf hfc,
    integral_image_neg_laplacian hd hR hf hfc hfs hp, sub_zero]

private theorem kelvinDenominator_nonneg {R : ℝ} (hR : 0 < R) (u v : Vec d) :
    0 ≤ kelvinDenominator R u v := by
  by_cases hv : v = 0
  · subst v
    simpa [kelvinDenominator, vecDot, vecNormSq] using sq_nonneg R
  · rw [kelvinDenominator_eq_image_sq hR hv]
    exact mul_nonneg (div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)) (vecNormSq_nonneg _)

private theorem kelvinDenominator_rescale {R : ℝ} (hR : 0 < R) (u v : Vec d) :
    kelvinDenominator R u v = R ^ 2 * kelvinDenominator 1 (R⁻¹ • u) (R⁻¹ • v) := by
  have hd : vecDot (R⁻¹ • u) (R⁻¹ • v) = R⁻¹ * (R⁻¹ * vecDot u v) := by
    rw [dot_smul_right, vecDot_comm (R⁻¹ • u) v, dot_smul_right, vecDot_comm v u]
  simp only [kelvinDenominator, hd, vecNormSq_smul]
  field_simp

local notation "Pair" => Vec d × Vec d

private theorem ballGreenImage_scale {R : ℝ} (hR : 0 < R) (c : Vec d) :
    (fun z : Pair => ballGreenImage c R z.1 z.2) =
      fun z => R ^ (2 - (d : ℝ)) * ballGreenImage 0 1
        (R⁻¹ • (z.1 - c)) (R⁻¹ • (z.2 - c)) := by
  funext z
  simp only [ballGreenImage, sub_zero]
  rw [kelvinDenominator_rescale hR, Real.mul_rpow (sq_nonneg _)
    (kelvinDenominator_nonneg (by norm_num) _ _)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    show ((2 : ℕ) : ℝ) * (1 - (d : ℝ) / 2) = 2 - d by push_cast; ring]
  ring

private theorem contDiff_kelvinDenominator (c : Vec d) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Pair => kelvinDenominator R (z.1 - c) (z.2 - c)) := by
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pair => z.1 - c) := by fun_prop
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pair => z.2 - c) := by fun_prop
  have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pair => vecDot (z.1 - c) (z.2 - c)) := by
    unfold vecDot
    exact ContDiff.sum fun i _ => ((contDiff_pi.mp h₁ i).mul (contDiff_pi.mp h₂ i))
  unfold kelvinDenominator
  simp only [div_eq_mul_inv]
  exact (contDiff_const.sub (contDiff_const.mul hdot)).add
    (((contDiff_vecNormSq.comp h₁).mul (contDiff_vecNormSq.comp h₂)).mul contDiff_const)

/-- The Kelvin image is jointly smooth wherever its denominator is positive.
In particular this includes the closed evaluation ball and every strictly interior pole. -/
theorem contDiffOn_ballGreenImage (c : Vec d) (R : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Pair => ballGreenImage c R z.1 z.2)
      {z | 0 < kelvinDenominator R (z.1 - c) (z.2 - c)} := by
  intro z hz
  exact (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hz)).comp z
    (contDiff_kelvinDenominator c R).contDiffAt)).contDiffWithinAt

/-- Joint smoothness at each point of positive Kelvin denominator. -/
theorem contDiffAt_ballGreenImage (c x p : Vec d) (R : ℝ)
    (h : 0 < kelvinDenominator R (x - c) (p - c)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pair => ballGreenImage c R z.1 z.2) (x, p) :=
  (contDiffOn_ballGreenImage c R).contDiffAt
    ((isOpen_lt continuous_const (contDiff_kelvinDenominator c R).continuous).mem_nhds h)

private theorem iteratedFDeriv_comp_dilate (n : ℕ) {a : ℝ} (ha : a ≠ 0)
    (f : Pair → ℝ) (z : Pair) :
    iteratedFDeriv ℝ n (fun v : Pair => f (a • v)) z =
      a ^ n • iteratedFDeriv ℝ n f (a • z) := by
  let e : Pair ≃L[ℝ] Pair := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ Pair
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e z)) n
  have hpre : e ⁻¹' (univ : Set Pair) = univ := preimage_univ
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have he (v : Pair) : e v = a • v := rfl
  ext m
  have hm := congrArg (fun M : Pair [×n]→L[ℝ] ℝ => M m) h
  simp only [Function.comp_def, he, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, smul_apply] at hm ⊢
  rw [hm]
  change (iteratedFDeriv ℝ n f (a • z)).toMultilinearMap (fun i => a • m i) = _
  rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

private theorem scaled_point_mem {c x p : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 ≤ θ)
    (hx : x ∈ euclideanClosedBall c R) (hp : p ∈ euclideanClosedBall c (θ * R)) :
    (R⁻¹ • (x - c), R⁻¹ • (p - c)) ∈
      (euclideanClosedBall (0 : Vec d) 1) ×ˢ (euclideanClosedBall 0 θ) := by
  have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
  have hp' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ hR.le)).mp hp
  constructor
  · rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero,
      vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact (div_le_iff₀ hR).2 (by simpa using hx')
  · rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθ, sub_zero,
      vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact (div_le_iff₀ hR).2 hp'

private theorem norm_iteratedFDeriv_ballGreenImage_scale {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (n : ℕ)
    {c x p : Vec d} (hx : x ∈ euclideanClosedBall c R)
    (hp : p ∈ euclideanClosedBall c (θ * R)) :
    ‖iteratedFDeriv ℝ n (fun z : Pair => ballGreenImage c R z.1 z.2) (x, p)‖ =
      R ^ (2 - (d : ℝ) - (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (fun z : Pair => ballGreenImage 0 1 z.1 z.2)
        (R⁻¹ • (x - c), R⁻¹ • (p - c))‖ := by
  let f : Pair → ℝ := fun z => ballGreenImage 0 1 z.1 z.2
  let z : Pair := (x, p)
  let c' : Pair := (c, c)
  have hmem := scaled_point_mem hR hθ₀ hx hp
  have hpos : 0 < kelvinDenominator 1 (R⁻¹ • (x - c) : Vec d) (R⁻¹ • (p - c) : Vec d) := by
    have hu := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mp hmem.1
    have hv := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθ₀).mp hmem.2
    simp only [sub_zero] at hu hv
    exact (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ₁) one_pos)).trans_le
      (kelvinDenominator_lower one_pos hθ₁.le hu (by simpa only [mul_one] using hv))
  have hopen : IsOpen {z : Pair | 0 < kelvinDenominator 1 (z.1 - 0) (z.2 - 0)} :=
    isOpen_lt continuous_const (contDiff_kelvinDenominator (0 : Vec d) 1).continuous
  have hdiff : ContDiffAt ℝ n f (R⁻¹ • (z - c')) := by
    apply ((contDiffOn_ballGreenImage (0 : Vec d) 1).contDiffAt (hopen.mem_nhds ?_)).of_le
      (by exact_mod_cast le_top)
    change 0 < kelvinDenominator 1 (R⁻¹ • (x - c) - 0 : Vec d) (R⁻¹ • (p - c) - 0 : Vec d)
    simpa only [sub_zero] using hpos
  have hdiff' : ContDiffAt ℝ n (fun w : Pair => f (R⁻¹ • w)) (z - c') := by
    apply hdiff.comp _ (contDiffAt_id.const_smul _)
  rw [ballGreenImage_scale hR]
  change ‖iteratedFDeriv ℝ n
    (fun w : Pair => R ^ (2 - (d : ℝ)) • f (R⁻¹ • (w - c'))) z‖ = _
  rw [iteratedFDeriv_comp_sub (f := fun w : Pair => R ^ (2 - (d : ℝ)) • f (R⁻¹ • w))]
  rw [iteratedFDeriv_const_smul_apply' hdiff', iteratedFDeriv_comp_dilate n (inv_ne_zero hR.ne')]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _), ← mul_assoc,
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
  rfl

/-- Uniform scaled bounds for the jointly differentiated Kelvin image with the pole in
a fixed interior fraction of the ball. Orders one and two give the gradient, Hessian
and mixed evaluation–pole derivative bounds used in Section 9 of an earlier version. -/
theorem norm_iteratedFDeriv_ballGreenImage_le (d n : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x p : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → p ∈ euclideanClosedBall c (θ * R) →
      ‖iteratedFDeriv ℝ n (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) (x, p)‖ ≤
        C * R ^ (2 - (d : ℝ) - (n : ℝ)) := by
  let K : Set (Vec d × Vec d) := (euclideanClosedBall (0 : Vec d) 1) ×ˢ (euclideanClosedBall 0 θ)
  let U : Set (Vec d × Vec d) := {z | 0 < kelvinDenominator 1 (z.1 - 0) (z.2 - 0)}
  have hK : IsCompact K :=
    (isCompact_euclideanClosedBall _ zero_le_one).prod (isCompact_euclideanClosedBall _ hθ₀)
  have hU : IsOpen U := isOpen_lt continuous_const (contDiff_kelvinDenominator (0 : Vec d) 1).continuous
  have hKU : K ⊆ U := by
    intro z hz
    have hu := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mp hz.1
    have hv := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθ₀).mp hz.2
    exact (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ₁) one_pos)).trans_le
      (kelvinDenominator_lower one_pos hθ₁.le hu (by simpa only [mul_one] using hv))
  have hc : ContinuousOn (iteratedFDeriv ℝ n (fun z : Vec d × Vec d => ballGreenImage 0 1 z.1 z.2)) U :=
    ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_ballGreenImage (0 : Vec d) 1)
      hU (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max M 0, le_max_right _ _, fun c x p R hR hx hp => ?_⟩
  rw [norm_iteratedFDeriv_ballGreenImage_scale hR hθ₀ hθ₁ n hx hp, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left
    ((hM _ (scaled_point_mem hR hθ₀ hx hp)).trans (le_max_left _ _)) (Real.rpow_nonneg hR.le _)

end

end IsotropicDrift.Foundations.NewtonGreen
