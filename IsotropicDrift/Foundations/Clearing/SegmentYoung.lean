/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Potentials.Kernel
import IsotropicDrift.Foundations.Potentials.Young
import PDEFoundation.PDE.DirichletGradientConvergence

/-! # The order-one Young estimate for the segment seed current -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Potentials

variable {d : ℕ}

private theorem segment_exponents {d : ℝ} (hd : 2 ≤ d) :
    let p := 4 * d / (4 * d - 1)
    let t := 12 * d / (4 * d - 3)
    1 ≤ p ∧ 1 ≤ t ∧ 1 / p + 1 / 3 = 1 + 1 / t ∧
      (d - 1) * p < d ∧ 1 - d + d / p = 3 / 4 := by
  dsimp only
  have hd₀ : 0 < d := by linarith
  have ha : 0 < 4 * d - 1 := by linarith
  have hb : 0 < 4 * d - 3 := by linarith
  refine ⟨(le_div_iff₀ ha).mpr (by linarith), (le_div_iff₀ hb).mpr (by linarith), ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [← mul_div_assoc, div_lt_iff₀ ha]
    nlinarith only [hd₀]
  · field_simp
    ring

/-- The estimate at Section 8 for a current dominated by the
truncated order-one kernel. The coefficient A is fixed before the radius and data. -/
theorem exists_segment_seed_young (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (R : ℝ), 0 < R →
      ∀ (K : Vec d → Vec d → Vec d),
        Measurable (fun w : Vec d × Vec d => K w.1 w.2) →
        (∀ x y, vecEuclideanNorm (K x y) ≤
          A * (euclideanBall (0 : Vec d) R).indicator (rieszKernelOne d) (x - y)) →
      ∀ f : Vec d → ℝ, Measurable f → MemLp f 3 volume →
      let G : Vec d → Vec d :=
        fun x => (∫ y, f y • (K x y).toHilbertVec).toVec
      let t := 12 * (d : ℝ) / (4 * d - 3)
      (∀ᵐ x ∂volume, Integrable (fun y => f y • (K x y).toHilbertVec) volume) ∧
      MemLp (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume ∧
      eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume ≤
        C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f 3 volume := by
  let t := 12 * (d : ℝ) / (4 * d - 3)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hp, ht, hex, hpd, hScale⟩ := segment_exponents hd'
  obtain ⟨B, hB, hK⟩ := exists_memLp_truncated_rieszKernelOne d hd
    (lt_of_lt_of_le zero_lt_one hp) hpd
  refine ⟨ENNReal.ofReal A * ENNReal.ofReal B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro R hR K hKm hKbd f hfm hf G _
  let k := (euclideanBall (0 : Vec d) R).indicator (rieszKernelOne d)
  obtain ⟨hk, hkn⟩ := hK R hR
  let major (x : Vec d) := ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ
  have hkm : Measurable k := (measurable_vecEuclideanNorm.pow_const _).indicator (measurableSet_euclideanBall _ _)
  have hGm : Measurable (fun x => vecEuclideanNorm (G x)) := by
    have hm : StronglyMeasurable (fun w : Vec d × Vec d => f w.2 • (K w.1 w.2).toHilbertVec) :=
      ((hfm.comp measurable_snd).smul (((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable).comp hKm)).stronglyMeasurable
    have hm' := hm.integral_prod_right' (ν := (volume : Measure (Vec d)))
    change Measurable (fun x => vecEuclideanNorm ((∫ y, f y • (K x y).toHilbertVec).toVec))
    simpa only [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, Vec.toHilbertVec_toVec] using hm'.measurable.norm
  have hAbsolute (x : Vec d) :
      (∫⁻ y, ‖f y • (K x y).toHilbertVec‖ₑ) ≤ ENNReal.ofReal A * major x := by
    have hMajor : major x = ∫⁻ y, ‖k (x - y)‖ₑ * ‖f y‖ₑ := by
      have h := lintegral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
        (fun y => ‖k y‖ₑ * ‖f (x - y)‖ₑ) x
      simpa only [sub_sub_cancel] using h.symm
    rw [hMajor, ← lintegral_const_mul _]
    · apply lintegral_mono
      intro y
      change ‖f y • (K x y).toHilbertVec‖ₑ ≤ ENNReal.ofReal A * (‖k (x - y)‖ₑ * ‖f y‖ₑ)
      rw [enorm_smul]
      have he' : ‖(K x y).toHilbertVec‖ₑ = ‖vecEuclideanNorm (K x y)‖ₑ := by
        rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
        rw [Real.enorm_of_nonneg (norm_nonneg _), ofReal_norm]
      rw [he', ← mul_assoc, mul_comm ‖f y‖ₑ]
      apply mul_le_mul_left
      rw [Real.enorm_of_nonneg (vecEuclideanNorm_nonneg _), Real.enorm_of_nonneg]
      · rw [← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (hKbd x y)
      · exact indicator_nonneg (fun z _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg z) _) _
    · exact (hkm.comp (measurable_const.sub measurable_id)).enorm.mul hfm.enorm
  have hPoint (x : Vec d) : ‖vecEuclideanNorm (G x)‖ₑ ≤ ENNReal.ofReal A * major x := by
    have he : ‖vecEuclideanNorm (G x)‖ₑ = ‖∫ y, f y • (K x y).toHilbertVec‖ₑ := by
      change ‖vecEuclideanNorm ((∫ y, f y • (K x y).toHilbertVec).toVec)‖ₑ = _
      rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, Vec.toHilbertVec_toVec]
      rw [Real.enorm_of_nonneg (norm_nonneg _), ofReal_norm]
    rw [he]
    exact (enorm_integral_le_lintegral_enorm _).trans (hAbsolute x)
  have hInt : ∀ᵐ x ∂volume, Integrable (fun y => f y • (K x y).toHilbertVec) volume := by
    have hMm : Measurable major := Measurable.lintegral_prod_right'
      ((hkm.comp measurable_snd).enorm.mul (hfm.comp (measurable_fst.sub measurable_snd)).enorm)
    have hn := eLpNorm_lintegral_convolution_enorm_le hp (by norm_num : (1 : ℝ) ≤ 3) ht
      hex hk.aestronglyMeasurable hfm.aestronglyMeasurable
    have ht₀ : 0 < t := (show (0 : ℝ) < 1 by norm_num).trans_le ht
    have hFin : eLpNorm major (ENNReal.ofReal t) volume < ∞ := hn.trans_lt
      (ENNReal.mul_lt_top hk.eLpNorm_lt_top (by simpa only [ENNReal.ofReal_ofNat] using hf.eLpNorm_lt_top))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr ht₀)
      ENNReal.ofReal_ne_top hMm.aestronglyMeasurable, ENNReal.toReal_ofReal ht₀.le,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr ht₀)] at hFin
    have hm := ae_lt_top' (μ := (volume : Measure (Vec d))) (hMm.pow_const t).aemeasurable
      (by simpa only [enorm_eq_self] using hFin.ne)
    filter_upwards [hm] with x hx
    have hx' := (ENNReal.rpow_lt_top_iff_of_pos ht₀).mp hx
    have hmeas : Measurable (fun y => K x y) := hKm.comp (measurable_const.prodMk measurable_id)
    exact ⟨(hfm.smul ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hmeas)).aestronglyMeasurable,
      (hAbsolute x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx')⟩
  let kA := A • k
  have hNorm := eLpNorm_lintegral_convolution_enorm_le hp (by norm_num : (1 : ℝ) ≤ 3) ht
    hex (hk.aestronglyMeasurable.const_smul A) hfm.aestronglyMeasurable
  have hMajor (x : Vec d) : (∫⁻ y, ‖kA y‖ₑ * ‖f (x - y)‖ₑ) = ENNReal.ofReal A * major x := by
    have hm : Measurable (fun y => ‖k y‖ₑ * ‖f (x - y)‖ₑ) :=
      hkm.enorm.mul (hfm.comp (measurable_const.sub measurable_id)).enorm
    change _ = ENNReal.ofReal A * ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro y
    change ‖A • k y‖ₑ * ‖f (x - y)‖ₑ = _
    rw [enorm_smul, Real.enorm_of_nonneg hA, mul_assoc]
  have hBound : eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume ≤
      (ENNReal.ofReal A * ENNReal.ofReal B) * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f 3 volume := by
    refine (eLpNorm_mono_enorm
      (g := fun x => ∫⁻ y, ‖kA y‖ₑ * ‖f (x - y)‖ₑ) hGm.aestronglyMeasurable ?_).trans ?_
    · intro x
      rw [enorm_eq_self, hMajor]
      exact hPoint x
    · have h : eLpNorm (fun x => ∫⁻ y, ‖kA y‖ₑ * ‖f (x - y)‖ₑ) (ENNReal.ofReal t) volume ≤
          eLpNorm kA (ENNReal.ofReal (4 * (d : ℝ) / (4 * d - 1))) volume * eLpNorm f 3 volume := by
        simpa only [ENNReal.ofReal_ofNat] using hNorm
      rw [show kA = A • k from rfl, eLpNorm_const_smul, Real.enorm_of_nonneg hA] at h
      rw [hScale, ENNReal.ofReal_mul hB.le] at hkn
      calc
        _ ≤ (ENNReal.ofReal A * eLpNorm k _ volume) * eLpNorm f 3 volume := h
        _ ≤ (ENNReal.ofReal A * (ENNReal.ofReal B * ENNReal.ofReal (R ^ (3 / 4 : ℝ)))) *
            eLpNorm f 3 volume := mul_le_mul_left (mul_le_mul_right hkn _) _
        _ = _ := by ac_rfl
  refine ⟨hInt, hBound.trans_lt ?_, hBound⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) hf.eLpNorm_lt_top

end IsotropicDrift.Foundations.Clearing
