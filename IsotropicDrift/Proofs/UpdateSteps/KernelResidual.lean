/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdateKernel.Skew
import IsotropicDrift.Foundations.NewtonForms.KernelDuality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The almost-everywhere residual of the update skew potential (Section 11) -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Convolution

namespace IsotropicDrift.Construction

open PDE Foundations Foundations.UpdateKernel Foundations.NewtonForms

variable {d : ℕ}

private theorem locallyIntegrable_compact_convolution {K F : Vec d → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hK : Integrable K volume)
    (hs : ∀ x ∉ euclideanClosedBall (0 : Vec d) S, K x = 0)
    (hF : LocallyIntegrable F volume) :
    LocallyIntegrable (fun x => ∫ y, K (x - y) * F y) volume := by
  apply locallyIntegrable_iff.mpr
  intro U hU
  let V := (fun q : Vec d × Vec d => q.1 - q.2) '' (U ×ˢ euclideanClosedBall 0 S)
  have hV : IsCompact V :=
    (hU.prod (isCompact_euclideanClosedBall 0 hS)).image (continuous_fst.sub continuous_snd)
  have hFc : Integrable (V.indicator F) volume :=
    (integrable_indicator_iff hV.measurableSet).mpr (hF.integrableOn_isCompact hV)
  have hconv := hFc.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK
  apply (hconv.restrict (s := U)).congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  change (∫ y, V.indicator F y * K (x - y)) = ∫ y, K (x - y) * F y
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change V.indicator F y * K (x - y) = K (x - y) * F y
  by_cases hy : x - y ∈ euclideanClosedBall 0 S
  · have hyV : y ∈ V := ⟨(x, x - y), ⟨hx, hy⟩, sub_sub_cancel x y⟩
    rw [indicator_of_mem hyV, mul_comm]
  · simp only [hs _ hy, mul_zero, zero_mul]

private theorem integrable_update_deriv (hd : 3 ≤ d) (kit : Kit d)
    (hΦ : MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) (j : Fin d) :
    Integrable (fun x => dGammaS kit S x j) volume := by
  let q := conjExp (2 * d : ℝ)
  let U := euclideanClosedBall (0 : Vec d) S
  let f := fun x => dGammaS kit S x j
  have hm : Measurable f := measurable_fderiv_apply_const ℝ _ _
  have hn : ∀ x, ‖f x‖ ≤ ‖vecEuclideanNorm (dGammaS kit S x)‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm (dGammaS kit S x) j
  obtain ⟨C, _, hC⟩ := exists_gammaS_conj_norm_le hd kit hΦ
  have hFin : eLpNorm (fun x => vecEuclideanNorm (dGammaS kit S x)) q volume < ⊤ :=
    ((le_self_add (a := eLpNorm _ q volume) (b := ENNReal.ofReal S * eLpNorm _ q volume)).trans
      (hC hS)).trans_lt ENNReal.ofReal_lt_top
  have hf : MemLp f q volume := by
    exact (eLpNorm_mono hm.aestronglyMeasurable hn).trans_lt hFin
  have hU := isCompact_euclideanClosedBall (0 : Vec d) hS.le
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have hq : 1 ≤ q := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    change 1 ≤ ENNReal.ofReal ((2 * d) / (2 * d - 1))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hs : Function.support f ⊆ U := by
    intro x hx
    by_contra hn
    exact hx (by simp only [f, dGammaS_eq_zero_off_ball hd kit hΦ hS hn, Pi.zero_apply])
  exact (integrableOn_iff_integrable_of_support_subset hs).mp ((hf.restrict U).integrable hq)

/-- The distributional divergence identity (Section 11) for any locally integrable weak gradients
of the matrix entries of the update potential. -/
theorem colDiv_jjNu_ae (hd : 3 ≤ d) (p : ConstructionParams d) (kit : Kit d)
    (hΦ : MollifierSpec kit.mollifier) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
    (hS : 0 < substepScale p n (ν + 1))
    (hdiv : IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν))
    (D : Fin d → Fin d → Vec d → Vec d)
    (hw : ∀ i j, HasWeakGradientOn univ (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (D i j))
    (hD : ∀ i j, LocallyIntegrable (fun x => D i j x i) volume) :
    let S := substepScale p n (ν + 1)
    let J := jNu p kit dat n σ Pm st ω ν
    ∀ᵐ x ∂volume, ∀ j, colDiv D x j =
      J x j - (∫ y, mollifierScaled kit.mollifier S (x - y) * J y j) +
      ∫ y, dGammaS kit S (x - y) j * dat.divJ ν y := by
  let S := substepScale p n (ν + 1)
  let J := jNu p kit dat n σ Pm st ω ν
  let G := fun j x => ∫ y, dGammaS kit S (x - y) j * dat.divJ ν y
  let M := fun j x => ∫ y, mollifierScaled kit.mollifier S (x - y) * J y j
  have hJ (i : Fin d) : LocallyIntegrable (fun x => J x i) volume :=
    locallyIntegrableOn_univ.mp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).locallyIntegrableOn_comp
        (hdiv.1.locallyIntegrableOn univ))
  have hmCont : ContDiff ℝ (⊤ : ℕ∞) (mollifierScaled kit.mollifier S) := by
    unfold mollifierScaled
    exact contDiff_const.mul (hΦ.1.comp (contDiff_id.const_smul S⁻¹))
  have hM (j : Fin d) : LocallyIntegrable (M j) volume := by
    refine locallyIntegrable_compact_convolution hS.le
      (hmCont.continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollifierScaled hΦ hS))
      (fun x hx => ?_) (hJ j)
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] at hx
    exact mollifierScaled_eq_zero hΦ hS hx.le
  have hG (j : Fin d) : LocallyIntegrable (G j) volume :=
    locallyIntegrable_compact_convolution hS.le (integrable_update_deriv hd kit hΦ hS j)
      (fun x hx => by rw [dGammaS_eq_zero_off_ball hd kit hΦ hS hx, Pi.zero_apply]) hdiv.2.1
  apply ae_all_iff.mpr
  intro j
  change (fun x => ∑ i, D i j x i) =ᵐ[volume] fun x => J x j - M j x + G j x
  have hL : LocallyIntegrable (fun x => ∑ i, D i j x i) volume :=
    locallyIntegrable_finsetSum Finset.univ fun i _ => hD i j
  have hR : LocallyIntegrable (fun x => J x j - M j x + G j x) volume :=
    ((hJ j).sub (hM j)).add (hG j)
  apply ae_eq_of_integral_contDiff_smul_eq hL hR
  intro ψ hψ hψc
  have he (i : Fin d) :
      (∫ x, jjNu p kit dat n σ Pm st ω ν x i j * euclideanCoordDeriv i ψ x) =
        -(∫ x, D i j x i * ψ x) := by
    simpa only [Measure.restrict_univ, euclideanCoordDeriv] using
      hw i j i ψ hψ hψc (subset_univ _)
  have hI (i : Fin d) : Integrable (fun x => jjNu p kit dat n σ Pm st ω ν x i j *
      euclideanCoordDeriv i ψ x) volume := by
    have htest := (contDiff_euclideanCoordDeriv hψ i).continuous
    have htestc := hasCompactSupport_euclideanCoordDeriv hψc i
    have hk (k l : Fin d) := integrable_kernel_convolution_mul
      (integrable_update_deriv hd kit hΦ hS k)
      (fun z hz => by rw [dGammaS_eq_zero_off_ball hd kit hΦ hS hz, Pi.zero_apply])
      (hJ l) htest htestc
    simp only [jjNu, Matrix.of_apply, sub_mul]
    exact (hk j i).sub (hk i j)
  have h := integral_updateSkew_column_of_div hd kit hΦ hS hJ hdiv.2.1
    (fun χ hχ hχc => by rw [hdiv.2.2 χ hχ hχc, neg_neg]; rfl) hψ hψc j
  change (∫ x, ∑ i, jjNu p kit dat n σ Pm st ω ν x i j * euclideanCoordDeriv i ψ x) =
    -(∫ x, (J x j - M j x + G j x) * ψ x) at h
  rw [integral_finsetSum _ fun i _ => hI i] at h
  simp_rw [he] at h
  have hDψ (i : Fin d) : Integrable (fun x => D i j x i * ψ x) volume :=
    (hD i j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  rw [Finset.sum_neg_distrib, ← integral_finsetSum (f := fun i x => D i j x i * ψ x)
    Finset.univ (fun i _ => hDψ i)] at h
  simp only [smul_eq_mul]
  simpa only [mul_comm (ψ _), ← Finset.sum_mul] using neg_injective h

end IsotropicDrift.Construction

end
