/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.AnnularPoincare
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.Poincare.ConnectedSobolev
import PDEFoundation.Sobolev.H1.Mean

/-!
# Critical Sobolev–Poincaré on round annuli

The critical estimate for the annular Poincaré estimates is obtained from the anchored Riesz bound
on the finite annulus cover. The ordinary Lebesgue estimate has no radius
factor and its constant depends only on dimension and the radius ratio.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations

open PDE

variable {d : ℕ}

private theorem exists_critical_sobolev_on_unit_roundAnnulus (hd : 3 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : H1Function (roundAnnulus (0 : Vec d) 1 q),
      MeanZeroOn (roundAnnulus (0 : Vec d) 1 q) u →
      eLpNormOn (roundAnnulus (0 : Vec d) 1 q) (ENNReal.ofReal (sobolevConjugate d 2)) u ≤
        C * euclideanFieldELpNormOn (roundAnnulus (0 : Vec d) 1 q) 2 u.grad := by
  classical
  let W := roundAnnulus (0 : Vec d) 1 q
  have hq0 := zero_lt_one.trans hq
  have hW := isOpen_roundAnnulus (0 : Vec d) 1 q
  have hWfin := volume_roundAnnulus_lt_top (0 : Vec d) 1 hq0.le
  obtain ⟨ι, hι, A, B, hcover, hA, hB, hseg⟩ := exists_segment_cover_roundAnnulus
    (d := d) zero_lt_one hq
  have hBdata (i : ι) : MeasurableSet (B i) ∧ 0 < volume (B i) ∧ B i ⊆ W := by
    obtain ⟨c, e, he, heq, hsub⟩ := hB i
    rw [heq]
    exact ⟨measurableSet_euclideanBall _ _, volume_euclideanBall_pos c he, by rwa [← heq]⟩
  have hdiam : ∀ x ∈ W, ∀ b ∈ W, vecEuclideanNorm (x - b) ≤ 2 * q := by
    intro x hx b hb
    have hx' := (mem_roundAnnulus zero_le_one hq0).mp hx
    have hb' := (mem_roundAnnulus zero_le_one hq0).mp hb
    simp only [sub_zero] at hx' hb'
    calc
      vecEuclideanNorm (x - b) ≤ vecEuclideanNorm x + vecEuclideanNorm (-b) :=
        sub_eq_add_neg x b ▸ vecEuclideanNorm_add_le x (-b)
      _ ≤ 2 * q := by rw [vecEuclideanNorm_neg]; linarith [hx'.2, hb'.2]
  obtain ⟨C, hC, h⟩ := Poincare.exists_critical_sobolev_of_segment_cover hd hW
    (isPreconnected_roundAnnulus_zero (by omega) zero_lt_one hq)
    (volume_roundAnnulus_pos (by omega) _ zero_le_one hq) hWfin A B hcover
    (fun i => (hA i).1) (fun i => (hA i).2) (fun i => (hBdata i).1)
    (fun i => (hBdata i).2.1) (fun i => (hBdata i).2.2) hseg
    (mul_pos (by norm_num) hq0) (fun x hx y hy => hdiam y hy x hx)
  refine ⟨C, hC, fun u hu => ?_⟩
  simpa only [integralAverage_eq_zero_of_meanZeroOn hu, sub_zero] using h u

private theorem critical_jacobian {a : ℝ} (ha : 0 < a) (hd : 3 ≤ d) :
    ‖a‖ₑ * ENNReal.ofReal (a ^ d) ^ (1 / ENNReal.ofReal (sobolevConjugate d 2)).toReal =
      ENNReal.ofReal (a ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  rw [Real.enorm_eq_ofReal_abs, abs_of_pos ha, ENNReal.ofReal_pow ha.le,
    toReal_one_div_ofReal_sobolevConjugate (by norm_num : (0 : ℝ) < 2) hd',
    ENNReal.ofReal_ofNat, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [← ENNReal.rpow_natCast (ENNReal.ofReal a), ← ENNReal.rpow_mul]
  nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal a)]
  have hsum : 1 + (d : ℝ) * (-(d : ℝ)⁻¹ + (2 : ℝ)⁻¹) = d * (2 : ℝ)⁻¹ := by
    field_simp
    ring
  rw [← ENNReal.rpow_add 1 _ (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top, hsum]

/-- Round-annular critical Sobolev–Poincaré with a constant depending only on
dimension and the ratio of outer to inner radius. -/
theorem exists_critical_sobolev_poincare_on_roundAnnulus (hd : 3 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z r (q * r)),
      eLpNormOn (roundAnnulus z r (q * r)) (ENNReal.ofReal (sobolevConjugate d 2))
        (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
        C * euclideanFieldELpNormOn (roundAnnulus z r (q * r)) 2 u.grad := by
  obtain ⟨C, hC, hunit⟩ := exists_critical_sobolev_on_unit_roundAnnulus hd hq
  refine ⟨C, hC, fun z r hr u => ?_⟩
  let U := roundAnnulus z r (q * r)
  let V := translateSet (-z) U
  let p := ENNReal.ofReal (sobolevConjugate d 2)
  let a := r⁻¹
  have ha : 0 < a := inv_pos.mpr hr
  have hR : 0 < q * r := mul_pos (zero_lt_one.trans hq) hr
  have hUfin := volume_roundAnnulus_lt_top z r hR.le
  have hUpos := volume_roundAnnulus_pos (by omega : 0 < d) z hr.le (lt_mul_of_one_lt_left hr hq)
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUfin.ne
  let f := u.subAverage
  have hf0 : MeanZeroOn U f := u.meanZeroOn_subAverage hUpos hUfin
  let v := f.translate (-z)
  let w := v.dilate ha
  have hv0 : MeanZeroOn V v := hf0.translate (-z)
  have hw0 : MeanZeroOn (a • V) w := hv0.dilate_of_pos ha
  have hV : V = roundAnnulus (0 : Vec d) r (q * r) := by
    dsimp [V, U]
    rw [translateSet_roundAnnulus, add_neg_cancel]
  have hscale : a • V = roundAnnulus (0 : Vec d) 1 q := by
    have har : a * r = 1 := inv_mul_cancel₀ hr.ne'
    have haq : a * (q * r) = q := by rw [mul_left_comm, har, mul_one]
    rw [hV, smul_roundAnnulus ha, smul_zero, har, haq]
  have htransport (W : Set (Vec d)) (hW : W = roundAnnulus (0 : Vec d) 1 q)
      (g : H1Function W) (hg : MeanZeroOn W g) :
      eLpNormOn W p g ≤ C * euclideanFieldELpNormOn W 2 g.grad := by
    subst W
    exact hunit g hg
  have hs := htransport _ hscale w hw0
  have hvalue : eLpNormOn (a • V) p w =
      ‖a‖ₑ * ENNReal.ofReal (a ^ d) ^ (1 / p).toReal * eLpNormOn V p v :=
    eLpNormOn_const_smul_comp_inv_smul_smul_set ha a V p v.toFun
      v.memL2.aestronglyMeasurable
  have hgrad : euclideanFieldELpNormOn (a • V) 2 w.grad =
      ENNReal.ofReal (a ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal * euclideanFieldELpNormOn V 2 v.grad :=
    eLpNormOn_comp_inv_smul_smul_set ha V 2 (fun x => vecEuclideanNorm (v.grad x))
      v.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [hvalue, critical_jacobian ha hd, hgrad, mul_left_comm C] at hs
  have hJac0 : ENNReal.ofReal (a ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 :=
    (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne'
  have hJacFin : ENNReal.ofReal (a ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ∞ := by finiteness
  have h := (ENNReal.mul_le_mul_iff_right hJac0 hJacFin).mp hs
  change eLpNormOn (translateSet (-z) U) p (fun x => f (x - (-z))) ≤
    C * eLpNormOn (translateSet (-z) U) 2 (fun x => vecEuclideanNorm (f.grad (x - (-z)))) at h
  rw [eLpNormOn_comp_subRight_translateSet (-z) U p f.toFun f.memL2.aestronglyMeasurable,
    eLpNormOn_comp_subRight_translateSet (-z) U 2 _
      f.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable] at h
  have heq : f.toFun = fun x => u x - integralAverage U u :=
    funext (H1Function.subAverage_apply u)
  have hgr : f.grad = u.grad := funext (H1Function.grad_subAverage u)
  rw [hgr, heq] at h
  exact h

/-- The ordinary Lebesgue Sobolev–Poincaré estimate at each exponent used in Section 13.
For fixed radius ratio, the scale factor is (r^{1+d/p-d/2}). -/
theorem exists_sobolev_poincare_on_roundAnnulus (hd : 3 ≤ d)
    {q p : ℝ} (hq : 1 < q) (hp : 2 ≤ p) (hpstar : p ≤ sobolevConjugate d 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z r (q * r)),
        eLpNormOn (roundAnnulus z r (q * r)) (ENNReal.ofReal p)
          (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
        C * ENNReal.ofReal (r ^ (1 + (d : ℝ) / p - d / 2)) *
          euclideanFieldELpNormOn (roundAnnulus z r (q * r)) 2 u.grad := by
  let W := roundAnnulus (0 : Vec d) 1 q
  let s := sobolevConjugate d 2
  let β := 1 / p - 1 / s
  have hp0 : 0 < p := (by norm_num : (0 : ℝ) < 2).trans_le hp
  have hs0 : 0 < s := hp0.trans_le hpstar
  have hβ : 0 ≤ β := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpstar)
  have hWfin : volume W ≠ ∞ := (volume_roundAnnulus_lt_top _ _ (zero_le_one.trans hq.le)).ne
  obtain ⟨C, hC, hs⟩ := exists_critical_sobolev_poincare_on_roundAnnulus hd hq
  refine ⟨C * (volume W) ^ β,
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hβ hWfin), fun z r hr u => ?_⟩
  let U := roundAnnulus z r (q * r)
  let f : Vec d → ℝ := fun x => u x - integralAverage U u
  have hf : AEStronglyMeasurable f (volumeOn U) :=
    u.memL2.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpstar) hf
  rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hs0.le, volumeOn,
    Measure.restrict_apply_univ] at hcomp
  have hset : U = translateSet z (r • W) := by
    change roundAnnulus z r (q * r) = translateSet z (r • roundAnnulus (0 : Vec d) 1 q)
    rw [smul_roundAnnulus hr, smul_zero, mul_one, mul_comm r q, translateSet_roundAnnulus, zero_add]
  have hvol : volume U = ENNReal.ofReal (r ^ d) * volume W := by
    rw [hset, volume_translateSet_eq, volume_smul_set_of_nonneg hr.le]
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hsc : (d : ℝ) * β = 1 + d / p - d / 2 := by
    unfold β s
    simp only [one_div]
    rw [inv_sobolevConjugate (by norm_num : (0 : ℝ) < 2) hd']
    field_simp
    ring
  have hvolpow : (volume U) ^ β =
      ENNReal.ofReal (r ^ (1 + (d : ℝ) / p - d / 2)) * (volume W) ^ β := by
    rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ hβ, ENNReal.ofReal_pow hr.le,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hr.le
        (by positivity : 0 ≤ (d : ℝ) * β), hsc]
  calc
    _ ≤ eLpNormOn U (ENNReal.ofReal s) f * (volume U) ^ β := hcomp
    _ ≤ (C * euclideanFieldELpNormOn U 2 u.grad) * (volume U) ^ β :=
      mul_le_mul_left (hs z r hr u) _
    _ = _ := by rw [hvolpow]; ring

/-- A critical inner-collar estimate with gradient and centering on the full padded round annulus. -/
theorem exists_critical_sobolev_poincare_on_padded_roundAnnulus (hd : 3 ≤ d)
    {a b q : ℝ} (ha : 1 < a) (hab : a < b) (hbq : b < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z r (q * r)),
      eLpNormOn (roundAnnulus z (a * r) (b * r)) (ENNReal.ofReal (sobolevConjugate d 2))
        (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
      C * euclideanFieldELpNormOn (roundAnnulus z r (q * r)) 2 u.grad := by
  have hq := ha.trans (hab.trans hbq)
  obtain ⟨C, hC, h⟩ := exists_critical_sobolev_poincare_on_roundAnnulus (d := d) hd hq
  refine ⟨C, hC, fun z r hr u => ?_⟩
  have hsub : roundAnnulus z (a * r) (b * r) ⊆ roundAnnulus z r (q * r) := by
    have ha0 := zero_lt_one.trans ha
    have hb0 := ha0.trans hab
    have hq0 := hb0.trans hbq
    intro x hx
    obtain ⟨hlo, hhi⟩ := (mem_roundAnnulus (mul_nonneg ha0.le hr.le) (mul_pos hb0 hr)).mp hx
    exact (mem_roundAnnulus hr.le (mul_pos hq0 hr)).mpr
      ⟨(lt_mul_of_one_lt_left hr ha).trans hlo, hhi.trans (mul_lt_mul_of_pos_right hbq hr)⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (h z r hr u)

end IsotropicDrift.Foundations
