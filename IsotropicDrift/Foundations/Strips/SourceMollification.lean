/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.SourceReflection
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import PDEFoundation.Sobolev.ClassicalGradient
public import Mathlib.Analysis.Convolution
import IsotropicDrift.Foundations.NewtonForms.MollifierScaling
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DeRham.KernelCancellation
import IsotropicDrift.Foundations.Potentials.Young
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification of the reflected source

The paper, Section 15, as used in
the drift bound in the paper.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.Strips

open NewtonGreen

variable {d : ℕ}

/-- Reflect across the faces, then convolve at length `R * μ`. -/
@[expose] noncomputable def cubeMollifiedSource (z : Vec d) (R μ : ℝ)
    (f : Vec d → ℝ) : Vec d → ℝ :=
  radialMollifier (R * μ) ⋆ cubeReflectedSource z R f

private theorem abs_reflectedSource_sub_le (z : Vec d) {R r s : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrR : r ≤ R) (hs : 0 < s) {f : Vec d → ℝ}
    (hf : holderSeminorm (closure (cube z R)) s f < ⊤) {x y : Vec d}
    (hx : x ∈ cube z R) (hy : y ∈ euclideanClosedBall 0 r) :
    |cubeReflectedSource z R f (x - y) - f x| ≤
      (holderSeminorm (cube z R) s f).toReal * r ^ s := by
  let lo := fun i => z i - R / 2
  let hi := fun i => z i + R / 2
  have hx' (i : Fin d) : lo i < x i ∧ x i < hi i := hx i (mem_univ _)
  have hx₃ : x ∈ Homogenization.Box3 lo hi := fun i _ => by
    change 2 * lo i - hi i < x i ∧ x i < 2 * hi i - lo i
    dsimp [lo, hi, lo, hi] at *
    exact ⟨by linarith only [(hx' i).1, hR], by linarith only [(hx' i).2, hR]⟩
  have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hy
  rw [sub_zero] at hy'
  have hxy₃ : x - y ∈ Homogenization.Box3 lo hi := fun i _ => by
    have hcoord := abs_le.mp ((abs_apply_le_vecEuclideanNorm y i).trans (hy'.trans hrR))
    change 2 * lo i - hi i < x i - y i ∧ x i - y i < 2 * hi i - lo i
    dsimp [lo, hi] at *
    exact ⟨by linarith only [(hx' i).1, hcoord.2], by linarith only [(hx' i).2, hcoord.1]⟩
  have he : cubeReflectedSource z R f x = f x := by
    rw [cubeReflectedSource, indicator_of_mem hx₃, Homogenization.Fold_of_mem
      (fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩)]
  have h := cubeReflectedSource_holder_le z hR hs hf _ hxy₃ _ hx₃
  rw [he, sub_sub_cancel_left, vecEuclideanNorm_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (vecEuclideanNorm_nonneg _) hy' hs.le) ENNReal.toReal_nonneg)

private theorem integral_weighted_diff_bound {g k : Vec d → ℝ} {Q : Set (Vec d)}
    (hk : Integrable k) (hQ : Function.support k ⊆ Q) {x : Vec d} {a B : ℝ}
    (hB : ∀ y ∈ Q, |g (x - y) - a| ≤ B) :
    |∫ y, k y * (g (x - y) - a)| ≤ B * ∫ y, |k y| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hk.abs.const_mul B)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, mul_comm B]
  by_cases hy : y ∈ Q
  · exact mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg _)
  · have hz : k y = 0 := not_not.mp (fun hy' => hy (hQ hy'))
    simp only [hz, abs_zero, zero_mul, le_rfl]

private theorem coordDeriv_convolution_eq {g k : Vec d → ℝ} (hg : LocallyIntegrable g volume)
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (x : Vec d) (i : Fin d) :
    classicalGradient (k ⋆ g) x i = ∫ y, euclideanCoordDeriv i k y * g (x - y) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have he : (k ⋆ g) = (g ⋆[L.flip, volume] k) := (convolution_flip L).symm
  rw [classicalGradient_apply, he, (hkc.hasFDerivAt_convolution_right L.flip hg hk x).fderiv,
    convolution_precompR_apply L.flip hg (hkc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]
  exact convolution_eq_swap L.flip |>.trans (integral_congr_ae (Eventually.of_forall fun _ => rfl))

private theorem abs_integral_coordDeriv_radialMollifier_le (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 < r → ∀ i : Fin d,
      (∫ y, |euclideanCoordDeriv i (radialMollifier r) y|) ≤ K * r⁻¹ := by
  obtain ⟨K, hK, hbound⟩ := NewtonForms.exists_coordDeriv_radialMollifier_bounds d
  refine ⟨K * (4 : ℝ) ^ d, by positivity, ?_⟩
  intro r hr i
  let D := euclideanCoordDeriv i (radialMollifier r)
  let V := cube (0 : Vec d) (4 * r)
  have hsub : Function.support D ⊆ euclideanClosedBall 0 r := by
    refine (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans ?_)
    rw [tsupport_radialMollifier_eq_closedBall d hr]
  have hV : euclideanClosedBall (0 : Vec d) r ⊆ V := by
    intro x hx
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hx
    rw [sub_zero] at hx'
    intro j _
    have hcoord := abs_le.mp ((abs_apply_le_vecEuclideanNorm x j).trans hx')
    change 0 - (4 * r) / 2 < x j ∧ x j < 0 + (4 * r) / 2
    exact ⟨by linarith only [hcoord.1, hr], by linarith only [hcoord.2, hr]⟩
  have hR : 0 < 4 * r := by positivity
  have hfin := (PoincareForms.volume_cube_lt_top (0 : Vec d) hR).ne
  have hi : Integrable D := (contDiff_euclideanCoordDeriv
    (contDiff_radialMollifier d r) i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_radialMollifier d hr) i)
  change (∫ y, |D y|) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    (fun x hx => show |D x| = 0 from abs_eq_zero.mpr
      (not_not.mp (fun h => hx (hV (hsub h)))))]
  refine (setIntegral_mono_on hi.abs.integrableOn (integrableOn_const hfin)
    (PoincareForms.isOpen_cube 0 (4 * r)).measurableSet
    (fun x _ => (hbound hr i x).1)).trans_eq ?_
  rw [setIntegral_const, measureReal_def, PoincareForms.volume_cube _ hR,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), smul_eq_mul, mul_pow]
  have hpow : r ^ d * r⁻¹ ^ d = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  calc
    _ = K * 4 ^ d * (r ^ d * r⁻¹ ^ d) * r⁻¹ := by ring
    _ = _ := by rw [hpow, mul_one]

private theorem topNorm_toReal_le_of_abs_le {U : Set (Vec d)} (hU : MeasurableSet U)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g (volumeOn U)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ U, |g x| ≤ A) : (eLpNorm g ∞ (volumeOn U)).toReal ≤ A := by
  rw [eLpNorm_exponent_top hg]
  have hb : eLpNormEssSup g (volumeOn U) ≤ ENNReal.ofReal A := by
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  simpa only [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- The two mollification estimates in Section 15.
The source scale `F` is `R ^ s * [f]_{C^{0,s}(U)}`. -/
theorem exists_cube_source_mollification_bounds (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R μ s : ℝ}, 0 < R → 0 < μ → μ ≤ 1 → 0 < s → s ≤ 1 →
      let U := cube z R
      ∀ {f : Vec d → ℝ}, holderSeminorm (closure U) s f < ⊤ →
      let g := cubeMollifiedSource z R μ f
      let F := R ^ s * (holderSeminorm U s f).toReal
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      eLpNorm g 2 (volumeOn U) ≤ ENNReal.ofReal C * eLpNorm f 2 (volumeOn U) ∧
      (eLpNorm (fun x => f x - g x) ∞ (volumeOn U)).toReal +
        R * μ * (eLpNorm (fun x => vecEuclideanNorm (classicalGradient g x)) ∞ (volumeOn U)).toReal ≤
        C * μ ^ s * F := by
  obtain ⟨K, hK, hDK⟩ := abs_integral_coordDeriv_radialMollifier_le d
  let A := ((3 : ℝ) ^ d) ^ ((1 : ℝ) / 2)
  let B := (d : ℝ) * K
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨A + (1 + B), by positivity, ?_⟩
  intro z R μ s hR hμ hμ₁ hs _hs₁ U f hf g F
  let r := R * μ
  let T := cubeReflectedSource z R f
  let k : Vec d → ℝ := radialMollifier r
  let M := (holderSeminorm U s f).toReal * r ^ s
  have hr : 0 < r := mul_pos hR hμ
  have hrR : r ≤ R := mul_le_of_le_one_right hR.le hμ₁
  have hM : 0 ≤ M := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)
  obtain ⟨hT, hTb⟩ := cubeReflectedSource_memLp_norm z hR hs hf
  have hTloc := hT.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hkc := hasCompactSupport_radialMollifier d hr
  have hks := contDiff_radialMollifier d r
  have hks₁ : ContDiff ℝ 1 k := hks.of_le (by simp)
  have hki : Integrable k volume := hks.continuous.integrable_of_hasCompactSupport hkc
  have hmass : (∫ y, k y) = 1 := integral_radialMollifier d hr
  have hgn : ContDiff ℝ (⊤ : ℕ∞) g :=
    hkc.contDiff_convolution_left _ hks hTloc
  refine ⟨hgn, ?_, ?_⟩
  · have hk1 : eLpNorm k 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_enorm hki.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hki]
      have he (y : Vec d) : ‖k y‖ = k y := Real.norm_of_nonneg (radialMollifier_nonneg hr y)
      simp only [he, hmass, ENNReal.ofReal_one]
    have hbnd := Potentials.eLpNorm_convolution_le_one (p := 2) (by norm_num) hki
      hT.aestronglyMeasurable
    rw [hk1, one_mul, ENNReal.ofReal_ofNat, hTb] at hbnd
    have hAeq : ENNReal.ofReal A = ((3 : ℝ≥0∞) ^ d) ^ ((1 : ℝ) / 2) := by
      dsimp [A]
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_pow (show 0 ≤ (3 : ℝ) by norm_num) d,
        ENNReal.ofReal_ofNat]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbnd.trans ?_)
    rw [← hAeq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity : 0 ≤ 1 + B))) le_rfl
  have hkSupp : Function.support k ⊆ euclideanClosedBall 0 r := by
    exact (subset_tsupport k).trans (tsupport_radialMollifier_eq_closedBall d hr).le
  have hdiff (x : Vec d) (hx : x ∈ U) :
      ∀ y ∈ euclideanClosedBall (0 : Vec d) r, |T (x - y) - f x| ≤ M := by
    intro y hy
    exact abs_reflectedSource_sub_le z hR hr hrR hs hf hx hy
  have hdiff_id (j : Vec d → ℝ) (hjc : HasCompactSupport j) (hjs : Continuous j)
      (x : Vec d) :
      (∫ y, j y * (T (x - y) - f x)) =
        (j ⋆ T) x - (∫ y, j y) * f x := by
    have hj : Integrable j volume := hjs.integrable_of_hasCompactSupport hjc
    have hint : Integrable (fun y => j y * T (x - y)) :=
      (hjc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hjs hTloc x).integrable
    simp_rw [mul_sub]
    rw [integral_sub hint (hj.mul_const _), integral_mul_const]
    rfl
  have hval (x : Vec d) (hx : x ∈ U) : |f x - g x| ≤ M := by
    have h := integral_weighted_diff_bound hki hkSupp (hdiff x hx)
    rw [hdiff_id k hkc hks.continuous x, hmass, one_mul, abs_sub_comm] at h
    have he (y : Vec d) : |k y| = k y := abs_of_nonneg (radialMollifier_nonneg hr y)
    change |f x - (k ⋆ T) x| ≤ M
    simpa only [he, hmass, mul_one] using h
  have hgrad (x : Vec d) (hx : x ∈ U) :
      vecEuclideanNorm (classicalGradient g x) ≤ B * r⁻¹ * M := by
    refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    calc
      _ ≤ ∑ i : Fin d, K * r⁻¹ * M := by
        apply Finset.sum_le_sum
        intro i _
        let j := euclideanCoordDeriv i k
        have hjc := hasCompactSupport_euclideanCoordDeriv hkc i
        have hjs := (contDiff_euclideanCoordDeriv hks i).continuous
        have hj : Integrable j := hjs.integrable_of_hasCompactSupport hjc
        have hjSupp : Function.support j ⊆ euclideanClosedBall 0 r :=
          (subset_tsupport j).trans ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans
            (tsupport_radialMollifier_eq_closedBall d hr).le)
        have hj0 : (∫ y, j y) = 0 := DeRham.integral_fderiv_basisVec_eq_zero hks₁ hkc i
        have h := integral_weighted_diff_bound hj hjSupp (hdiff x hx)
        rw [hdiff_id j hjc hjs x, hj0, zero_mul, sub_zero] at h
        change |classicalGradient (k ⋆ T) x i| ≤ _
        rw [coordDeriv_convolution_eq hTloc hks₁ hkc]
        exact h.trans ((mul_le_mul_of_nonneg_left (hDK hr i) hM).trans_eq (by ring))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [B]; ring
  have hU := (PoincareForms.isOpen_cube z R).measurableSet
  have hfmem : MemLp f 2 (volumeOn U) := by
    rw [memLp_iff]
    by_contra! htop
    have ht : eLpNorm f 2 (volumeOn U) = ⊤ := top_le_iff.mp htop
    have hc : 0 < ((3 : ℝ≥0∞) ^ d) ^ ((1 : ℝ) / 2) :=
      ENNReal.rpow_pos_of_nonneg (by positivity) (by norm_num)
    rw [ht, ENNReal.mul_top hc.ne'] at hTb
    exact hT.eLpNorm_ne_top hTb
  have hvn := topNorm_toReal_le_of_abs_le hU
    (hfmem.aestronglyMeasurable.sub hgn.continuous.aestronglyMeasurable) hM hval
  have hgg : Continuous (fun x => vecEuclideanNorm (classicalGradient g x)) :=
    continuous_vecEuclideanNorm.comp (hgn.of_le (by simp : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).continuous_classicalGradient
  have hGn := topNorm_toReal_le_of_abs_le hU hgg.aestronglyMeasurable
    (mul_nonneg (mul_nonneg hB (inv_nonneg.mpr hr.le)) hM)
    (fun x hx => by rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]; exact hgrad x hx)
  have hscale : M = μ ^ s * F := by
    dsimp [M, r, F]
    rw [Real.mul_rpow hR.le hμ.le]
    ring
  calc
    _ ≤ M + r * (B * r⁻¹ * M) := add_le_add hvn (mul_le_mul_of_nonneg_left hGn hr.le)
    _ = (1 + B) * M := by field_simp [hr.ne']
    _ ≤ (A + (1 + B)) * μ ^ s * F := by
      rw [mul_assoc (A + (1 + B)), ← hscale]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hM

end IsotropicDrift.Foundations.Strips
