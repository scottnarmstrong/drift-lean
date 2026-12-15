/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.NormalBox
public import IsotropicDrift.Foundations.Strips.NormalCollar
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.OneDimensional.UniformControl
import Mathlib.MeasureTheory.Integral.Average

/-!
# The smooth normal-strip estimates on a box

Fubini lifts the one-dimensional estimates in
p.local.affine#value-duality (Section 18 of an earlier version) to the coordinate slabs.
The normal derivative is a native coordinate of the classical gradient.
-/

public section

namespace IsotropicDrift.Foundations.Strips

open Set Filter MeasureTheory PDE

variable {n : ℕ}

private theorem insertNth_eq_line (i : Fin (n + 1)) (t : ℝ) (z : Vec n) :
    (i.insertNth t z : Vec (n + 1)) = (i.insertNth 0 z : Vec (n + 1)) + t • basisVec i := by
  -- Same native-coordinate identity as PDE.insertNth_eq_add in dimension two.
  ext k
  obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove k
  · simp [basisVec_apply]
  · simp [basisVec_apply, Fin.succAbove_ne]

private theorem contDiff_normalSection (i : Fin (n + 1)) (z : Vec n)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun t => f (i.insertNth t z)) := by
  rw [show (fun t => f (i.insertNth t z)) =
      (fun t : ℝ => f (i.insertNth 0 z + t • basisVec i)) by
        funext t
        rw [insertNth_eq_line i t z]]
  exact hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private theorem deriv_normalSection (i : Fin (n + 1)) (z : Vec n) (t : ℝ)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    deriv (fun r => f (i.insertNth r z)) t = classicalGradient f (i.insertNth t z) i := by
  rw [show (fun r => f (i.insertNth r z)) =
      (fun r : ℝ => f (i.insertNth 0 z + r • basisVec i)) by
        funext r
        rw [insertNth_eq_line i r z],
    classicalGradient_apply, insertNth_eq_line i t z]
  have hpath :
      HasDerivAt (fun r : ℝ => (i.insertNth 0 z : Vec (n + 1)) + r • basisVec i) (basisVec i) t := by
    simpa using ((hasDerivAt_id t).smul_const (basisVec i)).const_add (i.insertNth 0 z)
  have hF := (hf.differentiable one_ne_zero (i.insertNth 0 z + t • basisVec i)).hasFDerivAt
  exact (hF.comp_hasDerivAt t hpath).deriv

private theorem integrableOn_normalBox_sq
    {f : Vec (n + 1) → ℝ} (hf : Continuous f)
    (i : Fin (n + 1)) (lo hi : Vec n) (a b : ℝ) :
    IntegrableOn (fun x => f x ^ 2) (normalBox i lo hi a b) := by
  have hsub : normalBox i lo hi a b ⊆
      Icc (i.insertNth a lo : Vec (n + 1)) (i.insertNth b hi) := by
    intro x hx
    change i.insertNth a lo ≤ x ∧ x ≤ i.insertNth b hi
    constructor <;> intro j <;>
      obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
    · simpa using hx.1.1.le
    · simpa using (hx.2 k).1.le
    · simpa using hx.1.2.le
    · simpa using (hx.2 k).2.le
  exact ((hf.pow 2).integrableOn_Icc (μ := volume)).mono_set hsub

/-- A continuous function is square integrable on each bounded normal box. -/
theorem memL2On_normalBox_of_continuous
    {f : Vec (n + 1) → ℝ} (hf : Continuous f)
    (i : Fin (n + 1)) (lo hi : Vec n) (a b : ℝ) :
    MemL2On (normalBox i lo hi a b) f :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    (integrableOn_normalBox_sq hf i lo hi a b)

private theorem continuous_grad_coord {f : Vec (n + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin (n + 1)) :
    Continuous (fun x => classicalGradient f x i) := by
  simp only [classicalGradient_apply]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem normalSection_sq_data (i : Fin (n + 1)) (z : Vec n) (a b : ℝ)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    let v := fun t => f (i.insertNth t z)
    let g := fun t => classicalGradient f (i.insertNth t z) i
    ContinuousOn v (Icc a b) ∧ MemLp v 2 (volume.restrict (Ioo a b)) ∧
      MemLp g 2 (volume.restrict (Icc a b)) ∧ HasWeakDerivOnIoo a b v g := by
  intro v g
  have hv : ContDiff ℝ 1 v := contDiff_normalSection i z hf
  have hd : deriv v = g := funext (fun t => deriv_normalSection i z t hf)
  refine ⟨hv.continuous.continuousOn, ?_, ?_, hd ▸ HasWeakDerivOnIoo.of_contDiff hv⟩
  · exact (memLp_two_on_Icc_of_continuous hv.continuous).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  · rw [← hd]
    exact memLp_two_on_Icc_of_continuous (hv.continuous_deriv le_rfl)

private theorem sq_normalSection_le {v g : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hg : Continuous g) (hd : deriv v = g) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    v t ^ 2 ≤ (b - a)⁻¹ * (∫ x in Ioo a b, v x ^ 2) +
      2 * ∫ x in Ioo a b, |v x * g x| := by
  have hvol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  have hsq : IntegrableOn (fun x => v x ^ 2) (Icc a b) :=
    (hv.continuous.pow 2).continuousOn.integrableOn_Icc
  obtain ⟨s, hs, hmean⟩ := exists_le_setAverage
    (by rw [hvol]; positivity) (by rw [hvol]; exact ENNReal.ofReal_ne_top) hsq
  have hsmean : v s ^ 2 ≤ (b - a)⁻¹ * (∫ x in Ioo a b, v x ^ 2) := by
    simpa only [setAverage_eq, measureReal_def, hvol, integral_Icc_eq_integral_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul] using hmean
  have hfg : Continuous (fun x => v x * g x) := hv.continuous.mul hg
  have hderiv : deriv (fun x => v x ^ 2) = fun x => 2 * (v x * g x) := by
    funext x
    change deriv (v ^ 2) x = _
    rw [((hv.differentiable one_ne_zero x).hasDerivAt.pow 2).deriv, hd]
    ring
  have hbound {r q : ℝ} (hr : r ∈ Icc a b) (hq : q ∈ Icc a b) (hrq : r ≤ q) :
      |v q ^ 2 - v r ^ 2| ≤ 2 * ∫ x in Ioo a b, |v x * g x| := by
    have hFTC := intervalIntegral.integral_deriv_eq_sub' (a := r) (b := q)
      (fun x => v x ^ 2) hderiv
      (fun x _ => (hv.differentiable one_ne_zero x).pow 2)
      ((continuous_const.mul hfg).continuousOn)
    rw [← hFTC, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos two_pos]
    apply mul_le_mul_of_nonneg_left _ two_pos.le
    refine (intervalIntegral.abs_integral_le_integral_abs hrq).trans ?_
    rw [intervalIntegral.integral_of_le hrq, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioo]
    exact setIntegral_mono_set hfg.abs.continuousOn.integrableOn_Icc
      (.of_forall fun _ => abs_nonneg _) (.of_forall (Icc_subset_Icc hr.1 hq.2))
  have hvst : v t ^ 2 - v s ^ 2 ≤ 2 * ∫ x in Ioo a b, |v x * g x| := by
    rcases le_total s t with h | h
    · exact (le_abs_self _).trans (hbound hs ht h)
    · exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using hbound ht hs h)
  linarith only [hsmean, hvst]

/-- Squared slab mass bounded by the full box value and the integral of the
absolute product of the value with its normal derivative (Section 15 of an earlier version). -/
theorem setIntegral_normalBox_collar_sq_le (i : Fin (n + 1)) (lo hi : Vec n)
    {a b c e : ℝ} (hab : a < b) (hc : a ≤ c) (hce : c ≤ e) (he : e ≤ b)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in normalBox i lo hi c e, f x ^ 2) ≤
      (e - c) * ((b - a)⁻¹ * (∫ x in normalBox i lo hi a b, f x ^ 2) +
        2 * ∫ x in normalBox i lo hi a b, |f x * classicalGradient f x i|) := by
  have hfa := integrableOn_normalBox_sq hf.continuous i lo hi a b
  have hfs := integrableOn_normalBox_sq hf.continuous i lo hi c e
  have hga := integrableOn_normalBox_sq (continuous_grad_coord hf i) i lo hi a b
  have hpa := ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hfa).integrable_mul
    ((memLp_two_iff_integrable_sq (continuous_grad_coord hf i).aestronglyMeasurable).mpr hga)
  have hp : IntegrableOn (fun x => |f x * classicalGradient f x i|)
      (normalBox i lo hi a b) := hpa.abs
  have hFi := (integrable_normalBox_pullback i lo hi a b hfa).integral_prod_right
  have hGi := (integrable_normalBox_pullback i lo hi a b hp).integral_prod_right
  have hSi := (integrable_normalBox_pullback i lo hi c e hfs).integral_prod_right
  rw [setIntegral_normalBox_peel i lo hi _ _ hfs, setIntegral_normalBox_peel i lo hi _ _ hfa,
    setIntegral_normalBox_peel i lo hi _ _ hp, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hFi.const_mul _) (hGi.const_mul _), ← integral_const_mul]
  refine integral_mono_ae hSi (((hFi.const_mul _).add (hGi.const_mul _)).const_mul _)
    (.of_forall fun z => ?_)
  let v := fun t => f (i.insertNth t z)
  let g := fun t => classicalGradient f (i.insertNth t z) i
  have hv : ContDiff ℝ 1 v := contDiff_normalSection i z hf
  have hd : deriv v = g := funext (fun t => deriv_normalSection i z t hf)
  have hg : Continuous g := by
    rw [← hd]
    exact hv.continuous_deriv le_rfl
  have hfin : volume (Ioo c e) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hle := setIntegral_mono_on
    ((hv.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set
      (Ioo_subset_Icc_self : Ioo c e ⊆ Icc c e))
    (integrableOn_const (C := (b - a)⁻¹ * (∫ x in Ioo a b, v x ^ 2) +
      2 * ∫ x in Ioo a b, |v x * g x|) hfin) measurableSet_Ioo
    (fun t ht => sq_normalSection_le hv hg hd hab
      (Icc_subset_Icc hc he (Ioo_subset_Icc_self ht)))
  simpa only [setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hce), smul_eq_mul, Pi.pow_apply, v, g] using hle

/-- If the smooth field is zero on the touching face, the slab
Poincaré bound uses the derivative on that same slab (Section 18 of an earlier version). -/
theorem setIntegral_normalBox_endpoint_sq_le (i : Fin (n + 1)) (lo hi : Vec n)
    {a b c e : ℝ} (hab : a < b) (hc : a ≤ c) (hce : c ≤ e) (he : e ≤ b)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hz : ∀ z ∈ (univ : Set (Fin n)).pi (fun j => Ioo (lo j) (hi j)),
      f (i.insertNth c z) = 0 ∨ f (i.insertNth e z) = 0) :
    (∫ x in normalBox i lo hi c e, f x ^ 2) ≤
      (e - c) ^ 2 * ∫ x in normalBox i lo hi c e, (classicalGradient f x i) ^ 2 := by
  have hfs := integrableOn_normalBox_sq hf.continuous i lo hi c e
  have hgs := integrableOn_normalBox_sq (continuous_grad_coord hf i) i lo hi c e
  have hFi := (integrable_normalBox_pullback i lo hi c e hfs).integral_prod_right
  have hGi := (integrable_normalBox_pullback i lo hi c e hgs).integral_prod_right
  rw [setIntegral_normalBox_peel i lo hi _ _ hfs, setIntegral_normalBox_peel i lo hi _ _ hgs,
    ← integral_const_mul]
  refine integral_mono_ae hFi (hGi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.pi countable_univ
    (fun j _ => measurableSet_Ioo : ∀ j ∈ (univ : Set (Fin n)), MeasurableSet (Ioo (lo j) (hi j))))] with z hzT
  obtain ⟨hv, hv₂, hg, hw⟩ := normalSection_sq_data i z a b hf
  simpa only [integral_Icc_eq_integral_Ioo] using
    normal_endpoint_collar_sq_le hab hc hce he hv hv₂ hg hw (hz z hzT)

end IsotropicDrift.Foundations.Strips
