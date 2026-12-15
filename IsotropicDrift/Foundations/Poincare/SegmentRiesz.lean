/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.SegmentPoincare
public import IsotropicDrift.Foundations.Poincare.RieszL2
import PDEFoundation.Sobolev.Inequalities.ConvexRieszKernel
import IsotropicDrift.Foundations.Potentials.Riesz

/-!
# An anchored Riesz bound for weakly differentiable functions

the annular Poincaré estimates uses the mean over an interior reference set and integrates straight
segments from the observation set to the reference set. This is the
Sobolev counterpart of the squared segment estimate.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem ae_ae_ofReal_abs_sub_le_segment {W A B : Set (Vec d)}
    (hW : IsOpen W) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hseg : ∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W)
    {U : Vec d → ℝ} {G : Fin d → Vec d → ℝ} (hUm : Measurable U) (hGm : ∀ i, Measurable (G i))
    (hUl : LocallyIntegrable U volume) (hGl : ∀ i, LocallyIntegrable (G i) volume)
    (hweak : ∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ W → ∫ x, U x * fderiv ℝ φ x (basisVec i) = -∫ x, G i x * φ x) :
    ∀ᵐ x ∂volume.restrict A, ∀ᵐ b ∂volume.restrict B,
      ENNReal.ofReal |U x - U b| ≤
      ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (W.indicator (fun y => vecEuclideanNorm (fun i => G i y))
          (x + t • (b - x))) * ENNReal.ofReal (vecEuclideanNorm (x - b)) := by
  let g : Vec d → ℝ := W.indicator (fun y => vecEuclideanNorm (fun i => G i y))
  let F (x h : Vec d) : ℝ≥0∞ :=
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x + t • h)) * ENNReal.ofReal (vecEuclideanNorm h)
  have hgm : Measurable g := by
    refine (measurable_vecEuclideanNorm.comp ?_).indicator hW.measurableSet
    exact Measurable.of_eval hGm
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
      (f := fun q : (Vec d × Vec d) × ℝ =>
        ENNReal.ofReal (g (q.1.1 + q.2 • q.1.2)) * ENNReal.ofReal (vecEuclideanNorm q.1.2)) ?_
    exact (hgm.ennreal_ofReal.comp (by fun_prop)).mul
      ((measurable_vecEuclideanNorm.comp (measurable_snd.comp measurable_fst)).ennreal_ofReal)
  have hPred : MeasurableSet {p : Vec d × Vec d |
      p.1 ∈ A → p.1 + p.2 ∈ B → ENNReal.ofReal |U p.1 - U (p.1 + p.2)| ≤ F p.1 p.2} := by
    have hh := (measurable_fst hA).inter ((measurable_add hB).inter
      (measurableSet_lt hFm (continuous_abs.measurable.comp ((hUm.comp measurable_fst).sub (hUm.comp measurable_add))).ennreal_ofReal))
    convert hh.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage,
      not_and, not_lt]
    rfl

  have hAlmost : ∀ᵐ h : Vec d, ∀ᵐ x : Vec d,
      x ∈ A → x + h ∈ B → ENNReal.ofReal |U x - U (x + h)| ≤ F x h := by
    refine Eventually.of_forall fun h => ?_
    let Gh : Vec d → ℝ := fun y => ∑ i, G i y * h i
    have hGhm : Measurable Gh := Finset.measurable_sum _ fun i _ => (hGm i).mul_const _
    have hGhl : LocallyIntegrable Gh volume := by
      refine locallyIntegrable_finsetSum _ fun i _ => ?_
      have heq : (fun y => G i y * h i) = h i • G i := by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, mul_comm (h i)]
      rw [heq]
      exact (hGl i).smul (h i)
    filter_upwards [ae_sub_eq_integral_segment hW hUm hGhm hUl hGhl h
      (weak_derivative_in_direction hUl hGl hweak h)] with x hx hxA hxB
    have hs : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ W := by
      intro t ht
      have heq : (1 - t) • x + t • (x + h) = x + t • h := by module
      exact heq ▸ hseg x hxA (x + h) hxB t ht
    rw [abs_sub_comm, hx hs, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    dsimp only [F]
    rw [restrict_Ioc_eq_restrict_Icc]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [show g (x + t • h) = vecEuclideanNorm (fun i => G i (x + t • h)) from
      indicator_of_mem (hs t ht) _, ← ENNReal.ofReal_mul (vecEuclideanNorm_nonneg _),
      Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have hSwap : ∀ᵐ x : Vec d, ∀ᵐ h : Vec d,
      x ∈ A → x + h ∈ B → ENNReal.ofReal |U x - U (x + h)| ≤ F x h :=
    (Measure.ae_ae_comm hPred).mpr hAlmost
  refine (ae_restrict_iff' hA).mpr ?_
  filter_upwards [hSwap] with x hx hxA
  have hEq : ∀ᵐ b : Vec d, b ∈ B → ENNReal.ofReal |U x - U b| ≤ F x (b - x) := by
    have hp := (measurePreserving_sub_right (volume : Measure (Vec d)) x).quasiMeasurePreserving.ae hx
    filter_upwards [hp] with b hb
    have hb' := hb hxA
    have heq : x + (b - x) = b := by abel
    rwa [heq] at hb'
  refine (ae_restrict_iff' hB).mpr ?_
  filter_upwards [hEq] with b hb hbB
  simpa only [F, g, vecEuclideanNorm_sub_comm b x] using hb hbB

/-- Sobolev gain on a patch whose segments to a positive-volume reference set remain
inside the Sobolev domain. The constant displays the diameter and the reference volume. -/
theorem exists_eLpNorm_sub_average_le_of_segments_w1p (hd : 2 ≤ d)
    {s : ℝ} (hs : 1 < s) (hsd : s < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {W A B : Set (Vec d)},
    IsOpen W → MeasurableSet A → MeasurableSet B →
    A ⊆ W → B ⊆ W → volume W < ∞ → 0 < volume B →
    (∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W) →
    ∀ {D : ℝ}, 0 < D → (∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (x - b) ≤ D) →
    ∀ u : W1pFunction W (ENNReal.ofReal s),
      eLpNormOn A (ENNReal.ofReal (sobolevConjugate d s))
        (fun x => u x - integralAverage B u) ≤
        ENNReal.ofReal (((volume B).toReal)⁻¹) * ENNReal.ofReal (D ^ d / (d : ℝ)) *
          C * euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
  classical
  obtain ⟨C, _, hCbound⟩ := Potentials.exists_memLp_rieszLIntegralOne_abs d hd hs hsd
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun {W A B} hW hA hB hAW hBW hWfin hBpos hseg
    {D} hD hdiam u => ?_⟩
  let p := ENNReal.ofReal (sobolevConjugate d s)
  have hBfin := (measure_mono (μ := volume) hBW).trans_lt hWfin
  let L := ENNReal.ofReal (((volume B).toReal)⁻¹) * ENNReal.ofReal (D ^ d / (d : ℝ))
  have hs₁ : 1 ≤ ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs.le
  obtain ⟨U, G, hUm, hGm, hUl, hGl, hweak, hUae, hGae⟩ :=
    exists_measurable_weak_data_w1p hW hs₁ u
  let g : Vec d → ℝ := W.indicator (fun x => vecEuclideanNorm (fun i => G i x))
  have hgn (x) : 0 ≤ g x := by
    by_cases hx : x ∈ W
    · simpa only [g, indicator_of_mem hx] using vecEuclideanNorm_nonneg (fun i => G i x)
    · simp only [g, indicator_of_notMem hx, le_rfl]
  have hgm : Measurable g := by
    refine (measurable_vecEuclideanNorm.comp ?_).indicator hW.measurableSet
    exact Measurable.of_eval hGm
  have hGa : g =ᵐ[volume.restrict W] fun x => vecEuclideanNorm (u.grad x) := by
    have hcoords : ∀ᵐ x ∂volume.restrict W, ∀ i, G i x = u.grad x i := ae_all_iff.mpr hGae
    filter_upwards [ae_restrict_mem hW.measurableSet, hcoords] with x hx hxi
    dsimp only [g]
    rw [indicator_of_mem hx, funext hxi]
  have hGmem : MemLp g (ENNReal.ofReal s) volume := by
    have hrestr : MemLp g (ENNReal.ofReal s) (volume.restrict W) :=
      u.gradMemLp.memLp_vecEuclideanNorm.ae_eq hGa.symm
    refine (memLp_indicator_iff_restrict hW.measurableSet).mpr hrestr |>.ae_eq ?_
    filter_upwards with x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
    · simp only [g, indicator_of_notMem hx]
  have hGnorm : eLpNorm g (ENNReal.ofReal s) volume = euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
    have hgsupp : Function.support g ⊆ W := fun x hx => by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    rw [← eLpNorm_restrict_eq_of_support_subset hgm.aestronglyMeasurable hgsupp]
    exact eLpNorm_congr_ae hGa
  have hBae : U =ᵐ[volume.restrict B] u.toFun :=
    ae_restrict_of_ae_restrict_of_subset hBW hUae
  have hBint : IntegrableOn U B volume := by
    let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBfin.ne
    exact ((memLpOn_mono hBW u.memLp).ae_eq hBae.symm).integrable hs₁
  have hpoint : ∀ᵐ x ∂volume.restrict A,
      ENNReal.ofReal |u x - integralAverage B u| ≤ L * rieszLIntegral g x := by
    have hpair := ae_ae_ofReal_abs_sub_le_segment hW hA hB hseg hUm hGm hUl hGl hweak
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae_restrict_of_subset hAW hUae, hpair]
      with x hx hxe hpx
    rw [← hxe, ← integralAverage_congr_ae hBae]
    have hreal := norm_sub_integralAverage_le_volumeAverage_integral_norm_sub hBint
      hBpos hBfin x
    rw [Real.norm_eq_abs] at hreal
    have hInt : Integrable (fun b => ‖U x - U b‖) (volume.restrict B) :=
      ((integrableOn_const hBfin.ne (C := U x)).sub hBint).norm
    have h1 := (ENNReal.ofReal_le_ofReal hreal)
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun _ => norm_nonneg _)] at h1
    refine h1.trans ?_
    simp only [Real.norm_eq_abs]
    have h2 := lintegral_mono_ae hpx
    have h3 := lintegral_lintegral_segment_le_riesz (by omega)
      hgm.ennreal_ofReal x hD hB (hdiam x hx)
    exact (mul_le_mul_right (h2.trans h3) _).trans_eq (by rw [← mul_assoc]; rfl)
  have hf : AEStronglyMeasurable (fun x => u x - integralAverage B u) (volume.restrict A) :=
    (memLpOn_mono hAW u.memLp).aestronglyMeasurable.sub aestronglyMeasurable_const
  calc
    _ ≤ eLpNorm (L • rieszLIntegral g) p (volume.restrict A) := by
      apply eLpNorm_mono_enorm_ae hf
      simpa only [Real.enorm_eq_ofReal_abs, Pi.smul_apply, smul_eq_mul, enorm_eq_self] using hpoint
    _ ≤ eLpNorm (L • rieszLIntegral g) p volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := by
      have hp : p ≠ 0 := (ENNReal.ofReal_pos.mpr
        (sobolevConjugate_pos (zero_lt_one.trans hs) hsd)).ne'
      change eLpNorm (fun x => L * rieszLIntegral g x) p volume ≤ _
      rw [eLpNorm_ennreal_const_mul (measurable_rieszLIntegral hgm) hp ENNReal.ofReal_ne_top,
        ← hGnorm]
      have hg := (hCbound hGmem).2
      have heq : rieszLIntegralOne (fun y => |g y|) = rieszLIntegral g := by
        funext x
        simp only [rieszLIntegralOne, rieszKernelOne, rieszLIntegral, abs_of_nonneg (hgn _)]
      rw [heq] at hg
      calc
        _ ≤ L * (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) volume) :=
          mul_le_mul_right hg _
        _ = _ := (mul_assoc ..).symm

/-- Sobolev gain on a patch whose segments to a positive-volume reference set remain
inside the Sobolev domain. The gain is bounded by the gradient on the whole domain. -/
theorem eLpNorm_sub_average_le_of_segments_w1p (hd : 2 ≤ d)
    {s : ℝ} (hs : 1 < s) (hsd : s < d) {W A B : Set (Vec d)}
    (hW : IsOpen W) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hWfin : volume W < ∞) (hBpos : 0 < volume B)
    (hseg : ∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (x - b) ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : W1pFunction W (ENNReal.ofReal s),
      eLpNormOn A (ENNReal.ofReal (sobolevConjugate d s))
        (fun x => u x - integralAverage B u) ≤ C * euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
  obtain ⟨C, hC, hP⟩ := exists_eLpNorm_sub_average_le_of_segments_w1p hd hs hsd
  exact ⟨ENNReal.ofReal (((volume B).toReal)⁻¹) * ENNReal.ofReal (D ^ d / (d : ℝ)) * C,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hC,
    hP hW hA hB hAW hBW hWfin hBpos hseg hD hdiam⟩

/-- Sobolev gain on a patch whose segments to a positive-volume reference set remain
inside the Sobolev domain. The gain is bounded by the gradient on the whole domain. -/
theorem eLpNorm_sub_average_le_of_segments (hd : 3 ≤ d) {W A B : Set (Vec d)}
    (hW : IsOpen W) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hWfin : volume W < ∞) (hBpos : 0 < volume B)
    (hseg : ∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (x - b) ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : H1Function W,
      eLpNormOn A (ENNReal.ofReal (sobolevConjugate d 2))
        (fun x => u x - integralAverage B u) ≤ C * euclideanFieldELpNormOn W 2 u.grad := by
  have hsd : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  obtain ⟨C, hC, h⟩ := eLpNorm_sub_average_le_of_segments_w1p (by omega)
    (by norm_num : (1 : ℝ) < 2) hsd hW hA hB hAW hBW hWfin hBpos hseg hD hdiam
  refine ⟨C, hC, fun u => ?_⟩
  let v : W1pFunction W (ENNReal.ofReal 2) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
      gradMemLp := by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2
      hasWeakGradient := u.hasWeakGradient }
  simpa only [ENNReal.ofReal_ofNat] using h v


end IsotropicDrift.Foundations.Poincare
