/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentPoincare
public import IsotropicDrift.Foundations.Poincare.ChartSobolev
public import IsotropicDrift.Foundations.Poincare.OrthantSobolev

/-!
# Subcritical Sobolev–Poincaré on the physical crescent

The normalized scalar Sobolev estimate for the annular Poincaré estimates on the attached shells
of Section 4 of an earlier version. The chart constants are uniform over the admissible frames,
the curvature coefficients, and the choice of exposed faces.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem rpow_coe_pow_ne_top (K : ℝ≥0) {e : ℝ} (he : 0 ≤ e) :
    (((K : ℝ≥0∞)^d) ^ e) ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg he (by finiteness)

/-- Uniform Sobolev–Poincaré modulo constants on the attached crescent,
for every subcritical input exponent. -/
theorem exists_uniform_sobolev_poincare_on_physicalCrescent (hd : 2 ≤ d) {q s : ℝ}
    (hq : 1 < q) (K : ℝ) (hs : 1 < s) (hsd : s < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (u : W1pFunction (physicalCrescent T β I q) (ENNReal.ofReal s)),
        ∃ c : ℝ, eLpNormOn (physicalCrescent T β I q)
          (ENNReal.ofReal (sobolevConjugate d s)) (fun x => u x - c) ≤
          C * euclideanFieldELpNormOn (physicalCrescent T β I q) (ENNReal.ofReal s) u.grad := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_sobolev_poincare_on_orthantShell hd hq hs hsd
  obtain ⟨F, G, hBounds⟩ := exists_uniform_crescentChart_bounds (d := d) q K hq
  let M := (d : ℝ)^2 * (G : ℝ)^2
  let p := ENNReal.ofReal (sobolevConjugate d s)
  refine ⟨((G : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * C * ENNReal.ofReal (Real.sqrt M) *
    ((F : ℝ≥0∞) ^ d) ^ (1 / s), ?_, fun T β hT hTinv hβ hsmall I u => ?_⟩
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (rpow_coe_pow_ne_top G (by positivity)) hC)
        ENNReal.ofReal_ne_top)
      (rpow_coe_pow_ne_top F (by positivity))
  have hA := isOpen_orthantShell I q
  have hB := isOpen_physicalCrescent T β I q
  have hsh := roundAnnulus_subset_paddedClosedShell (d := d) hq
  have hb (x : Vec d) (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) :=
    crescent_enclosure_of_small T β hq hsmall (hsh hx)
  have hpos (x : Vec d) (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) : x ≠ 0 :=
    vecEuclideanNorm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsh hx).1)
  obtain ⟨hL₁, hL₂, hDer⟩ := hBounds T β hT hTinv hβ hsmall
  exact sobolev_poincare_of_chart hs.le hA hB
    ((contDiffOn_crescentChartInv T β hq hsmall).mono inter_subset_left)
    (measurable_crescentChartInv T β) (measurable_crescentChart T β)
    (mapsTo_crescentChartInv hq T β I hb) (mapsTo_crescentChart hq T β I hb)
    (fun x hx => crescentChart_chartInv T β (hpos x hx.1) (hb x hx.1))
    (fun x hx => crescentChartInv_chart T β (hpos x hx.1) (hb x hx.1))
    (hL₂.mono (inter_subset_left.trans hsh)) (hL₁.mono (inter_subset_left.trans hsh))
    (by positivity) (fun x hx => hDer x hx.1) (hP I) u


private theorem critical_value_jacobian {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hsd : s < d) :
    ‖a‖ₑ * ENNReal.ofReal (a ^ d) ^ (1 / ENNReal.ofReal (sobolevConjugate d s)).toReal =
      ENNReal.ofReal (a ^ d) ^ (1 / ENNReal.ofReal s).toReal := by
  have hd0 : (0 : ℝ) < d := hs.trans hsd
  rw [Real.enorm_eq_ofReal_abs, abs_of_pos ha, ENNReal.ofReal_pow ha.le,
    toReal_one_div_ofReal_sobolevConjugate hs hsd, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hs.le, one_div]
  simp only [← ENNReal.rpow_natCast (ENNReal.ofReal a), ← ENNReal.rpow_mul]
  nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal a)]
  have hsum : 1 + (d : ℝ) * (-(d : ℝ)⁻¹ + s⁻¹) = d * s⁻¹ := by
    field_simp
    ring
  rw [← ENNReal.rpow_add 1 _ (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top, hsum]

/-- Critical Sobolev–Poincaré modulo constants on the physical crescent is
invariant under translation and rescaling. -/
theorem exists_uniform_sobolev_poincare_on_scaledPhysicalCrescent (hd : 2 ≤ d)
    {q s : ℝ} (hq : 1 < q) (K : ℝ) (hs : 1 < s) (hsd : s < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (scaledPhysicalCrescent z R T β I q) (ENNReal.ofReal s),
        ∃ c : ℝ, eLpNormOn (scaledPhysicalCrescent z R T β I q)
          (ENNReal.ofReal (sobolevConjugate d s)) (fun x => u x - c) ≤
          C * euclideanFieldELpNormOn (scaledPhysicalCrescent z R T β I q)
            (ENNReal.ofReal s) u.grad := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_sobolev_poincare_on_physicalCrescent hd hq K hs hsd
  refine ⟨C, hC, fun T β hT hTi hβ hsmall I z R hR u => ?_⟩
  let Ω := physicalCrescent T β I q
  let U := scaledPhysicalCrescent z R T β I q
  let V := translateSet (-z) U
  let a := R⁻¹
  let p := ENNReal.ofReal (sobolevConjugate d s)
  let S := ENNReal.ofReal s
  have ha : 0 < a := inv_pos.mpr hR
  have hV : V = R • Ω := by
    dsimp only [V, U, scaledPhysicalCrescent]
    rw [translateSet_translateSet, add_neg_cancel, translateSet_zero]
  have hscale : a • V = Ω := by
    rw [hV, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  let v := u.translate (-z)
  let w := v.dilate ha
  have hunit (W : Set (Vec d)) (hW : W = Ω) (f : W1pFunction W S) :
      ∃ c : ℝ, eLpNormOn W p (fun x => f x - c) ≤ C * euclideanFieldELpNormOn W S f.grad := by
    subst W
    exact hP T β hT hTi hβ hsmall I f
  obtain ⟨c, hc⟩ := hunit _ hscale w
  let b := a⁻¹ * c
  have he : (fun x => w x - c) = fun x => a * (v (a⁻¹ • x) - b) := by
    funext x
    change a * v (a⁻¹ • x) - c = _
    dsimp only [b]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hvala : AEStronglyMeasurable (fun x => v x - b) (volumeOn V) :=
    v.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hvalue := eLpNormOn_const_smul_comp_inv_smul_smul_set ha a V p
    (fun x => v x - b) hvala
  have hgrad : euclideanFieldELpNormOn (a • V) S w.grad =
      ENNReal.ofReal (a ^ d) ^ (1 / S).toReal * euclideanFieldELpNormOn V S v.grad :=
    eLpNormOn_comp_inv_smul_smul_set ha V S (fun x => vecEuclideanNorm (v.grad x))
      v.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [he] at hc
  change eLpNormOn (a • V) p (fun x => a • (v (a⁻¹ • x) - b)) ≤
    C * euclideanFieldELpNormOn (a • V) S w.grad at hc
  rw [hvalue, critical_value_jacobian ha (zero_lt_one.trans hs) hsd, hgrad,
    mul_left_comm C] at hc
  have hJac0 : ENNReal.ofReal (a ^ d) ^ (1 / S).toReal ≠ 0 :=
    (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne'
  have hJacFin : ENNReal.ofReal (a ^ d) ^ (1 / S).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have h := (ENNReal.mul_le_mul_iff_right hJac0 hJacFin).mp hc
  refine ⟨b, ?_⟩
  change eLpNormOn (translateSet (-z) U) p (fun x => u (x - (-z)) - b) ≤
    C * eLpNormOn (translateSet (-z) U) S (fun x => vecEuclideanNorm (u.grad (x - (-z)))) at h
  rw [eLpNormOn_comp_subRight_translateSet (-z) U p (fun x => u x - b)
    (u.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const),
    eLpNormOn_comp_subRight_translateSet (-z) U S _
      u.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable] at h
  exact h

end IsotropicDrift.Foundations.Poincare
