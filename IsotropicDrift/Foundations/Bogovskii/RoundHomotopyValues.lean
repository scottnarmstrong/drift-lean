/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundKernel
public import PDEFoundation.Sobolev.Inequalities.ConvexRieszOperator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Values of the round homotopy

The source-variable formula in Section 4 of an earlier version and its use in
Section 11 of an earlier version. The skew integral has a pointwise Riesz majorant.
-/

public section

open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE MeasureTheory Set

/-- The skew field given by the source-variable kernel on a round solve ball. -/
@[expose] noncomputable def roundHomotopy {d : ℕ} (c : Vec d) (R : ℝ)
    (θ : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) : Mat d :=
  fun i j => ∫ z in euclideanBall c R,
    roundHomotopyKernel θ x z i * F z j - roundHomotopyKernel θ x z j * F z i

/-- The matrix field is skew under interchange of its two entries. -/
theorem roundHomotopy_apply_swap {d : ℕ} (c : Vec d) (R : ℝ)
    (θ : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) (i j : Fin d) :
    roundHomotopy c R θ F x j i = -roundHomotopy c R θ F x i j := by
  unfold roundHomotopy
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => (neg_sub _ _).symm)

/-- Each round-homotopy value is supported in the solve ball when the density
vanishes outside that ball. -/
theorem roundHomotopy_eq_zero_of_notMem_ball {d : ℕ} {c x : Vec d} {R : ℝ}
    {θ : Vec d → ℝ} {F : Vec d → Vec d}
    (hR : 0 < R) (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hx : x ∉ euclideanBall c R) :
    roundHomotopy c R θ F x = 0 := by
  ext i j
  unfold roundHomotopy
  rw [setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0)]
  · exact integral_zero _ _
  intro z hz
  simp only [roundHomotopyKernel_eq_zero_of_notMem_ball hR hzero hx hz, Pi.zero_apply,
    zero_mul, sub_self]

/-- The native vector kernel is jointly measurable for continuous densities. -/
theorem measurable_roundHomotopyKernel {d : ℕ} {θ : Vec d → ℝ} (hθ : Continuous θ) :
    Measurable (fun q : Vec d × Vec d => roundHomotopyKernel θ q.1 q.2) := by
  let f : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    q.2 * (1 + q.2) ^ (d - 2) * θ (q.1.1 + q.2 • (q.1.1 - q.1.2))
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  exact (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.smul
    (measurable_fst.sub measurable_snd)

private theorem roundHomotopy_congr_ae {d : ℕ} (c : Vec d) (R : ℝ)
    (θ : Vec d → ℝ) {F G : Vec d → Vec d}
    (h : F =ᵐ[volume.restrict (euclideanBall c R)] G) :
    roundHomotopy c R θ F = roundHomotopy c R θ G := by
  funext x
  ext i j
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

/-- Each entry of the skew integral is measurable, even for data given by
an almost-everywhere measurable representative on the ball. -/
theorem measurable_roundHomotopy_apply {d : ℕ} (c : Vec d) (R : ℝ)
    {θ : Vec d → ℝ} (hθ : Continuous θ) {F : Vec d → Vec d}
    (hF : AEMeasurable F (volume.restrict (euclideanBall c R))) (i j : Fin d) :
    Measurable (fun x => roundHomotopy c R θ F x i j) := by
  rw [roundHomotopy_congr_ae c R θ hF.ae_eq_mk]
  have hK := measurable_roundHomotopyKernel hθ
  have hF' : Measurable (fun q : Vec d × Vec d => hF.mk F q.2) :=
    hF.measurable_mk.comp measurable_snd
  have hprod : Measurable (fun q : Vec d × Vec d =>
      roundHomotopyKernel θ q.1 q.2 i * hF.mk F q.2 j -
      roundHomotopyKernel θ q.1 q.2 j * hF.mk F q.2 i) :=
    (((measurable_pi_apply i).comp hK).mul ((measurable_pi_apply j).comp hF')).sub
      (((measurable_pi_apply j).comp hK).mul ((measurable_pi_apply i).comp hF'))
  exact (hprod.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (euclideanBall c R))).measurable

private theorem abs_skew_entry_le {d : ℕ} (a b : Vec d) (i j : Fin d) :
    |a i * b j - a j * b i| ≤ 2 * vecEuclideanNorm a * vecEuclideanNorm b := by
  calc
    _ ≤ |a i * b j| + |a j * b i| := abs_sub _ _
    _ ≤ vecEuclideanNorm a * vecEuclideanNorm b +
        vecEuclideanNorm a * vecEuclideanNorm b := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (abs_apply_le_vecEuclideanNorm a i) (abs_apply_le_vecEuclideanNorm b j)
          (abs_nonneg _) (vecEuclideanNorm_nonneg _))
        (mul_le_mul (abs_apply_le_vecEuclideanNorm a j) (abs_apply_le_vecEuclideanNorm b i)
          (abs_nonneg _) (vecEuclideanNorm_nonneg _))
    _ = _ := by ring

private theorem inv_pow_eq_riesz_power (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (k + 1))⁻¹ = r ^ ((1 : ℝ) - (↑(k + 2) : ℝ)) := by
  rw [show (1 : ℝ) - (↑(k + 2) : ℝ) = -(↑(k + 1) : ℝ) by push_cast; ring,
    Real.rpow_neg hr, Real.rpow_natCast]

private theorem abs_homotopy_integrand_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R)
    (F : Vec (k + 2) → Vec (k + 2)) (i j : Fin (k + 2)) :
    |roundHomotopyKernel θ x z i * F z j - roundHomotopyKernel θ x z j * F z i| ≤
      (4 * 4 ^ (k + 1) * M) *
        (vecEuclideanNorm (x - z) ^ ((1 : ℝ) - (↑(k + 2) : ℝ)) * vecEuclideanNorm (F z)) := by
  by_cases h : x = z
  · subst z
    simp only [roundHomotopyKernel, sub_self, smul_zero, Pi.zero_apply, zero_mul,
      abs_zero, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec (k + 2)) = 0)]
    rw [Real.zero_rpow (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) - (↑(k + 2) : ℝ) ≠ 0)]
    simp
  · calc
      _ ≤ 2 * vecEuclideanNorm (roundHomotopyKernel θ x z) * vecEuclideanNorm (F z) :=
        abs_skew_entry_le _ _ _ _
      _ ≤ 2 * (2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1)) *
          vecEuclideanNorm (F z) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (vecEuclideanNorm_roundHomotopyKernel_le hθ hR hzero hM hx hz h) (by norm_num))
          (vecEuclideanNorm_nonneg _)
      _ = _ := by
        rw [div_eq_mul_inv, inv_pow_eq_riesz_power k (vecEuclideanNorm_nonneg _)]
        ring

/-- Each entry of the skew field is bounded pointwise by the order-one Riesz
potential of the Euclidean size of the input. -/
theorem enorm_roundHomotopy_apply_le_riesz {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) {F : Vec (k + 2) → Vec (k + 2)}
    (hF : AEMeasurable F (volume.restrict (euclideanBall c R)))
    (i j : Fin (k + 2)) :
    ‖roundHomotopy c R θ F x i j‖ₑ ≤
      ENNReal.ofReal (4 * 4 ^ (k + 1) * M) *
        lintegralRieszOn (euclideanBall c R) (fun z => ENNReal.ofReal (vecEuclideanNorm (F z))) x := by
  have hM0 : 0 ≤ M := by
    simpa only [zero_mul] using
      (le_div_iff₀ (pow_pos hR (k + 2))).mp ((abs_nonneg _).trans (hM c))
  have hkernel : ∀ z : Vec (k + 2),
      0 ≤ vecEuclideanNorm (x - z) ^ ((1 : ℝ) - (↑(k + 2) : ℝ)) :=
    fun _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _
  unfold roundHomotopy lintegralRieszOn
  rw [← lintegral_const_mul'' _]
  · refine (enorm_integral_le_lintegral_enorm _).trans
      (setLIntegral_mono' (measurableSet_euclideanBall c R) fun z hz => ?_)
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hkernel z), ← ENNReal.ofReal_mul
      (show 0 ≤ 4 * 4 ^ (k + 1) * M by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_homotopy_integrand_le hθ hR hzero hM hx hz _ i j)
  · exact ((measurable_rieszKernelPair (k + 2)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable.mul
        (measurable_vecEuclideanNorm.comp_aemeasurable hF).ennreal_ofReal

/-- Integration of the Riesz majorant gives an ordinary L¹ bound on each
skew entry with the integral of the radial kernel as its constant. -/
theorem lintegral_enorm_roundHomotopy_apply_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2)) {F : Vec (k + 2) → Vec (k + 2)}
    (hF : AEMeasurable F (volume.restrict (euclideanBall c R)))
    (i j : Fin (k + 2)) :
    (∫⁻ x in euclideanBall c R, ‖roundHomotopy c R θ F x i j‖ₑ) ≤
      ENNReal.ofReal (4 * 4 ^ (k + 1) * M) *
        (∫⁻ z in euclideanBall (0 : Vec (k + 2)) (2 * R + 1),
          ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - (↑(k + 2) : ℝ)))) *
        ∫⁻ y in euclideanBall c R, ENNReal.ofReal (vecEuclideanNorm (F y)) := by
  let U := euclideanBall c R
  let f := fun z => ENNReal.ofReal (vecEuclideanNorm (F z))
  have hf : AEMeasurable f (volume.restrict U) :=
    (measurable_vecEuclideanNorm.comp_aemeasurable hF).ennreal_ofReal
  let A := ENNReal.ofReal (4 * 4 ^ (k + 1) * M)
  calc
    _ ≤ ∫⁻ x in U, A * lintegralRieszOn U f x :=
      setLIntegral_mono' (measurableSet_euclideanBall c R)
        (fun _ hx => enorm_roundHomotopy_apply_le_riesz hθ hR hzero hM hx hF i j)
    _ = A * ∫⁻ x in U, lintegralRieszOn U f x :=
      lintegral_const_mul _ (measurable_lintegralRieszOn U hf)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (lintegral_lintegralRieszOn_le
        (isOpenBoundedConvexDomain_euclideanBall c hR)
        (hasEuclideanDiameterLE_euclideanBall c hR) (by positivity) hf)

/-- An integrable Euclidean input has integrable skew entries on the ball. -/
theorem integrableOn_roundHomotopy_apply {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2)) {F : Vec (k + 2) → Vec (k + 2)}
    (hF : AEMeasurable F (volume.restrict (euclideanBall c R)))
    (hInt : IntegrableOn (fun x => vecEuclideanNorm (F x)) (euclideanBall c R))
    (i j : Fin (k + 2)) :
    IntegrableOn (fun x => roundHomotopy c R θ F x i j) (euclideanBall c R) := by
  refine ⟨(measurable_roundHomotopy_apply c R hθ hF i j).aestronglyMeasurable, ?_⟩
  apply (lintegral_enorm_roundHomotopy_apply_le hθ hR hzero hM hF i j).trans_lt
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_riesz_kernel_euclideanBall_lt_top (by omega) (by positivity)))
    hInt.lintegral_lt_top

end IsotropicDrift.Foundations.Bogovskii
