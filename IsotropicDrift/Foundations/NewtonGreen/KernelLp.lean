/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.RadialIntegral
public import PDEFoundation.Analysis.Newtonian.Potential.KernelLipschitz
public import PDEFoundation.Sobolev.Trace.Smooth.Scalar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Newton gradient norms

Local (L^q) bounds and the (L^{2d/(2d-1)}) translation estimate used in
Section 9 of an earlier version.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

private theorem eLpNorm_of_powerBound {μ : Measure (Vec d)} {q C K : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) {f g : Vec d → ℝ} (hf : Measurable f)
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (hK : ∫ x, g x ∂μ ≤ K)
    (hbound : ∀ᵐ x ∂μ, |f x| ^ q ≤ C ^ q * g x) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * K ^ q⁻¹) := by
  have hK0 : 0 ≤ K := (integral_nonneg hg0).trans hK
  rw [PDE.TraceLane.eLpNorm_eq_lintegral_ofReal_rpow hq hf.aestronglyMeasurable, one_div]
  have hl : (∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ) ≤ ENNReal.ofReal (C ^ q * K) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (C ^ q * g x) ∂μ :=
        lintegral_mono_ae (hbound.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (C ^ q * ∫ x, g x ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hg.const_mul _)
            (Filter.Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg hC _) (hg0 x)),
          integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hC _))
  calc
    _ ≤ ENNReal.ofReal (C ^ q * K) ^ q⁻¹ := ENNReal.rpow_le_rpow hl (inv_nonneg.mpr hq.le)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hC _) hK0)
        (inv_nonneg.mpr hq.le), Real.mul_rpow (Real.rpow_nonneg hC _) hK0, ← Real.rpow_mul hC,
        mul_inv_cancel₀ hq.ne', Real.rpow_one]

private theorem eLpNorm_radial_majorant_ball [NeZero d] {q C s R : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hR : 0 < R) (hs : -(d : ℝ) < s * q)
    {f : Vec d → ℝ} (hf : Measurable f) (hbound : ∀ x, |f x| ≤ C * vecEuclideanNorm x ^ s) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (euclideanBall 0 R)) ≤
      ENNReal.ofReal (C * (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
        (s * q + d)) ^ q⁻¹ * R ^ (s + (d : ℝ) / q))) := by
  have h := eLpNorm_of_powerBound hq hC hf (integrableOn_radialPower_ball hs hR)
    (fun x => Real.rpow_nonneg (vecEuclideanNorm_nonneg x) _)
    (le_of_eq (integral_radialPower_ball hs hR)) (Filter.Eventually.of_forall fun x => by
      have h := Real.rpow_le_rpow (abs_nonneg _) (hbound x) hq.le
      rwa [Real.mul_rpow hC (Real.rpow_nonneg (vecEuclideanNorm_nonneg x) _),
        ← Real.rpow_mul (vecEuclideanNorm_nonneg x)] at h)
  convert h using 2
  have ht : 0 < s * q + (d : ℝ) := by linarith
  rw [show (d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal *
      (R ^ (s * q + d) / (s * q + d)) =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (s * q + d)) *
        R ^ (s * q + d) by ring]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  congr 3
  field_simp

/-- Exact-scale radial power bound at an arbitrary pole. -/
theorem eLpNorm_radialPower_ball [NeZero d] {q s R : ℝ} (hq : 0 < q)
    (hs : -(d : ℝ) < s * q) (hR : 0 < R) (x : Vec d) :
    eLpNorm (fun y => vecEuclideanNorm (y - x) ^ s) (ENNReal.ofReal q)
      (volume.restrict (euclideanBall x R)) ≤
        ENNReal.ofReal ((((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
          (s * q + d)) ^ q⁻¹) * R ^ (s + (d : ℝ) / q)) := by
  have hpre : (fun y : Vec d => y - x) ⁻¹' euclideanBall 0 R = euclideanBall x R := by
    ext y
    simp only [mem_preimage, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
  have htr := (measurePreserving_sub_right volume x).restrict_preimage_emb
    (measurableEmbedding_subRight x) (euclideanBall 0 R)
  rw [hpre] at htr
  let g : Vec d → ℝ := fun y => vecEuclideanNorm y ^ s
  have hg : Measurable g := measurable_vecEuclideanNorm.pow_const _
  change eLpNorm (g ∘ (fun y => y - x)) _ _ ≤ _
  rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable htr]
  simpa only [one_mul] using eLpNorm_radial_majorant_ball hq zero_le_one hR hs hg (fun y => by
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg y) s)])

/-- The Euclidean magnitude of the Newton gradient has the subcritical ball bound.
The exponent records the exact scaling, and the constant depends only on dimension and exponent. -/
theorem eLpNorm_newtonKernel_ball (hd : 2 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun y => vecEuclideanNorm (newtonKernel (y - x))) (ENNReal.ofReal q)
          (volume.restrict (euclideanBall x R)) ≤
        ENNReal.ofReal (C * R ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  let _ : NeZero d := ⟨by omega⟩
  have hs : -(d : ℝ) < (1 - (d : ℝ)) * q := by linarith
  let C := newtonConst d * (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
        ((1 - (d : ℝ)) * q + d)) ^ q⁻¹)
  refine ⟨C, mul_nonneg newtonConst_nonneg (Real.rpow_nonneg
    (div_nonneg (by positivity) (by linarith)) _), fun x R hR => ?_⟩
  have hm : Measurable (fun y : Vec d => vecEuclideanNorm (newtonKernel y)) :=
    measurable_vecEuclideanNorm.comp measurable_newtonKernel
  have hpre : (fun y : Vec d => y - x) ⁻¹' euclideanBall 0 R = euclideanBall x R := by
    ext y
    simp only [mem_preimage, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
  have htr := (measurePreserving_sub_right volume x).restrict_preimage_emb
    (measurableEmbedding_subRight x) (euclideanBall 0 R)
  rw [hpre] at htr
  change eLpNorm ((fun z : Vec d => vecEuclideanNorm (newtonKernel z)) ∘ (fun y => y - x))
    _ _ ≤ _
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable htr]
  simpa only [C, mul_assoc] using
    eLpNorm_radial_majorant_ball hq newtonConst_nonneg hR hs hm (fun z => by
      rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact vecEuclideanNorm_newtonKernel_le z)

/-- The Newton gradient magnitude belongs to the stated subcritical local (L^q) space. -/
theorem memLp_newtonKernel_ball (hd : 2 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) (x : Vec d) {R : ℝ} (hR : 0 < R) :
    MemLp (fun y => vecEuclideanNorm (newtonKernel (y - x))) (ENNReal.ofReal q)
      (volume.restrict (euclideanBall x R)) := by
  obtain ⟨C, _, hC⟩ := eLpNorm_newtonKernel_ball hd hq hsub
  exact (hC x R hR).trans_lt ENNReal.ofReal_lt_top

private theorem eLpNorm_radial_majorant_exterior [NeZero d] {q C s R : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hR : 0 < R) (hs : s * q < -(d : ℝ))
    {f : Vec d → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ (euclideanBall (0 : Vec d) R)ᶜ, |f x| ≤ C * vecEuclideanNorm x ^ s) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (euclideanBall 0 R)ᶜ) ≤
      ENNReal.ofReal (C * (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
        (-(s * q + d))) ^ q⁻¹ * R ^ (s + (d : ℝ) / q))) := by
  have hb := ae_restrict_of_forall_mem (μ := volume) (measurableSet_euclideanBall (0 : Vec d) R).compl hbound
  have h := eLpNorm_of_powerBound hq hC hf (integrableOn_radialPower_exterior hs hR)
    (fun x => Real.rpow_nonneg (vecEuclideanNorm_nonneg x) _)
    (le_of_eq (integral_radialPower_exterior hs hR)) (hb.mono fun x hx => by
      have hp := Real.rpow_le_rpow (abs_nonneg _) hx hq.le
      rwa [Real.mul_rpow hC (Real.rpow_nonneg (vecEuclideanNorm_nonneg x) _),
        ← Real.rpow_mul (vecEuclideanNorm_nonneg x)] at hp)
  convert h using 2
  have ht : 0 < -(s * q + (d : ℝ)) := by linarith
  rw [show (d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal *
      (R ^ (s * q + d) / (-(s * q + d))) =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (-(s * q + d))) *
        R ^ (s * q + d) by ring]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  congr 3
  field_simp

private theorem newtonKernel_component_ball {q : ℝ} {d : ℕ} {v : Vec d} {i : Fin d}
    {R : ℝ} :
    eLpNorm (fun x => newtonKernel (x - v) i) (ENNReal.ofReal q)
      (volume.restrict (euclideanBall v R)) ≤
    eLpNorm (fun x => vecEuclideanNorm (newtonKernel (x - v))) (ENNReal.ofReal q)
      (volume.restrict (euclideanBall v R)) := by
  apply eLpNorm_mono_real
  · exact ((measurable_pi_apply i).comp (measurable_newtonKernel.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  · exact fun x => abs_apply_le_vecEuclideanNorm _ i

private theorem newtonKernel_near_bound {q C : ℝ} (hC : 0 ≤ C)
    (hq : 1 ≤ q) (hexp : 1 - (d : ℝ) + d / q = 1 / 2)
    (hball : ∀ (v : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun x => vecEuclideanNorm (newtonKernel (x - v))) (ENNReal.ofReal q)
        (volume.restrict (euclideanBall v R)) ≤
      ENNReal.ofReal (C * R ^ (1 - (d : ℝ) + (d : ℝ) / q)))
    (v : Vec d) (hv : v ≠ 0) (i : Fin d) :
    eLpNorm (fun x => newtonKernel (x - v) i - newtonKernel x i) (ENNReal.ofReal q)
      (volume.restrict (euclideanBall 0 (2 * vecEuclideanNorm v))) ≤
      ENNReal.ofReal (C * ((3 : ℝ) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ)) *
        vecEuclideanNorm v ^ (1 / 2 : ℝ)) := by
  let r := vecEuclideanNorm v
  have hr : 0 < r := vecEuclideanNorm_pos_iff.mpr hv
  have hsub : euclideanBall (0 : Vec d) (2 * r) ⊆ euclideanBall v (3 * r) := by
    intro x hx
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * r), sub_zero] at hx
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 3 * r)]
    have htri := vecEuclideanNorm_add_le x (-v)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri
    change _ ≤ _ + r at htri
    linarith
  have h₁ := (eLpNorm_mono_measure (fun x => newtonKernel (x - v) i)
    (Measure.restrict_mono_set volume hsub)).trans
    (newtonKernel_component_ball.trans (hball v (3 * r) (by positivity)))
  have h₂ := newtonKernel_component_ball (v := 0) (i := i) (q := q) |>.trans
    (hball 0 (2 * r) (by positivity))
  simp only [sub_zero] at h₂
  have hp : 1 ≤ ENNReal.ofReal q := by simpa using hq
  change eLpNorm ((fun x => newtonKernel (x - v) i) - (fun x => newtonKernel x i)) _ _ ≤ _
  apply (eLpNorm_sub_le hp).trans
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [hexp, ← ENNReal.ofReal_add (by positivity) (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  congr 1
  ring

private theorem newtonKernel_far_bound [NeZero d] {q : ℝ} (hq : 0 < q) (hq1 : 1 < q)
    (hexp : -(d : ℝ) + d / q = -(1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Vec d), v ≠ 0 → ∀ i : Fin d,
      eLpNorm (fun x => newtonKernel (x - v) i - newtonKernel x i) (ENNReal.ofReal q)
        (volume.restrict (euclideanBall 0 (2 * vecEuclideanNorm v))ᶜ) ≤
        ENNReal.ofReal (C * vecEuclideanNorm v ^ (1 / 2 : ℝ)) := by
  let A := newtonConst d * (1 + 2 * (d : ℝ)) * (2 : ℝ) ^ d
  have hA : 0 ≤ A := by dsimp [A]; positivity [newtonConst_nonneg (d := d)]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsub : -(d : ℝ) * q < -(d : ℝ) := by nlinarith
  let B := ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
        (-(-(d : ℝ) * q + d))) ^ q⁻¹
  have hB : 0 ≤ B := by dsimp [B]; exact Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _
  refine ⟨A * B * (2 : ℝ) ^ (-(1 / 2 : ℝ)), by positivity, fun v hv i => ?_⟩
  let r := vecEuclideanNorm v
  have hr : 0 < r := vecEuclideanNorm_pos_iff.mpr hv
  have hR : 0 < 2 * r := by positivity
  have hmeas : Measurable (fun x => newtonKernel (x - v) i - newtonKernel x i) := by
    have h : Measurable (fun x : Vec d => newtonKernel x i) :=
      (measurable_pi_apply i).comp measurable_newtonKernel
    exact (h.comp (measurable_id.sub measurable_const)).sub h
  have h := eLpNorm_radial_majorant_exterior hq (mul_nonneg hA hr.le) hR hsub hmeas
    (fun x hx => by
      have hx' : 2 * r ≤ vecEuclideanNorm x := by
        simpa only [mem_compl_iff, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero, not_lt] using hx
      have hx0 : 0 < vecEuclideanNorm x := hR.trans_le hx'
      refine (abs_newtonKernel_apply_sub_le i hx0 hx').trans_eq ?_
      rw [← Real.rpow_neg_natCast, Real.div_rpow hx0.le (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, Real.rpow_natCast]
      change _ = A * r * vecEuclideanNorm x ^ (-(d : ℝ))
      dsimp [A, r]
      ring)
  refine h.trans_eq ?_
  change ENNReal.ofReal (A * r * (B * (2 * r) ^ (-(d : ℝ) + d / q))) =
    ENNReal.ofReal (A * B * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))
  rw [hexp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  congr 1
  calc
    _ = A * B * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (r * r ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by
      have he := Real.rpow_add_one hr.ne' (-(1 / 2 : ℝ))
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, mul_comm] at he
      rw [← he]

/-- The Newton gradient translation estimate with the manuscript's (q=2d/(2d-1)).
It is global in the integration variable and bounds each component by a dimensional
constant times the square root of the Euclidean translation distance. -/
theorem eLpNorm_newtonKernel_sub_halfHolder (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Vec d) (i : Fin d),
      eLpNorm (fun x => newtonKernel (x - v) i - newtonKernel x i)
        (ENNReal.ofReal ((2 * (d : ℝ)) / (2 * (d : ℝ) - 1))) volume ≤
        ENNReal.ofReal (C * vecEuclideanNorm v ^ (1 / 2 : ℝ)) := by
  let _ : NeZero d := ⟨by omega⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let q := (2 * (d : ℝ)) / (2 * (d : ℝ) - 1)
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hq1 : 1 < q := (lt_div_iff₀ hden).2 (by linarith)
  have hq : 0 < q := zero_lt_one.trans hq1
  have hexp : (d : ℝ) / q = d - 1 / 2 := by
    dsimp [q]
    field_simp
  have hsub : ((d : ℝ) - 1) * q < d := by
    rw [← lt_div_iff₀ hq, hexp]
    linarith
  obtain ⟨Cb, hCb, hb⟩ := eLpNorm_newtonKernel_ball hd hq hsub
  obtain ⟨Cf, hCf, hf⟩ := newtonKernel_far_bound (d := d) hq hq1 (by linarith)
  let Cn := Cb * ((3 : ℝ) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ))
  have hCn : 0 ≤ Cn := by dsimp [Cn]; positivity
  refine ⟨Cn + Cf, add_nonneg hCn hCf, fun v i => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp
  let A := euclideanBall (0 : Vec d) (2 * vecEuclideanNorm v)
  let f : Vec d → ℝ := fun x => newtonKernel (x - v) i - newtonKernel x i
  have hm : MeasurableSet A := measurableSet_euclideanBall _ _
  have hp : 1 ≤ ENNReal.ofReal q := by simpa using hq1.le
  have hsplit : f = A.indicator f + Aᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  change eLpNorm f (ENNReal.ofReal q) volume ≤ _
  conv_lhs => rw [hsplit]
  refine (eLpNorm_add_le hp).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm, eLpNorm_indicator_eq_eLpNorm_restrict hm.compl]
  refine (add_le_add (newtonKernel_near_bound hCb hq1.le (by linarith) hb v hv i)
    (hf v hv i)).trans_eq ?_
  have hn := Real.rpow_nonneg (vecEuclideanNorm_nonneg v) (1 / 2 : ℝ)
  rw [← ENNReal.ofReal_add (mul_nonneg hCn hn) (mul_nonneg hCf hn), add_mul]

end

end IsotropicDrift.Foundations.NewtonGreen
