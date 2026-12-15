/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Potentials.Hedberg

/-! # Strong L^p bounds for the order-one Riesz potential

Hedberg's bound and EllipticRegularityLean's strong maximal inequality give the gain of integrability
used in Section 4 of an earlier version, (E.3), of the paper.
-/

public section

namespace IsotropicDrift.Foundations.Potentials

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ}

private theorem aemeasurable_kernel_mul_enorm {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEMeasurable (fun z : Vec d × Vec d =>
      ENNReal.ofReal (rieszKernelOne d (z.1 - z.2)) * ‖g z.2‖ₑ) (volume.prod volume) :=
  (ENNReal.measurable_ofReal.comp
    (measurable_rieszKernelOne.comp (measurable_fst.sub measurable_snd))).aemeasurable.mul
      hg.enorm.comp_snd

private theorem aestronglyMeasurable_rieszPotentialOne {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (rieszPotentialOne g) volume := by
  have hm : AEStronglyMeasurable (fun z : Vec d × Vec d =>
      rieszKernelOne d (z.1 - z.2) * g z.2) (volume.prod volume) :=
    (measurable_rieszKernelOne.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hg.comp_snd
  exact hm.integral_prod_right'

private theorem eLpNorm_const_mul_ennreal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (c : ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => c * f x) (ENNReal.ofReal q) μ = c * eLpNorm f (ENNReal.ofReal q) μ := by
  have hq' : ENNReal.ofReal q ≠ 0 := by positivity
  have hm : AEMeasurable (fun x => c * f x) μ := aemeasurable_const.mul hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq' ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul'' _ (hf.pow_const q), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Strong fractional integration for the absolute potential, with exponent
q = dh/(d-h). This bound also serves integrals dominated by the order-one kernel. -/
theorem exists_memLp_rieszLIntegralOne_abs (d : ℕ) (hd : 2 ≤ d) {h : ℝ}
    (hh : 1 < h) (hhd : h < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, MemLp g (ENNReal.ofReal h) volume →
      MemLp (rieszLIntegralOne (fun y => |g y|)) (ENNReal.ofReal (d * h / (d - h))) volume ∧
      eLpNorm (rieszLIntegralOne (fun y => |g y|)) (ENNReal.ofReal (d * h / (d - h))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal h) volume := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh0 : 0 < h := zero_lt_one.trans hh
  let q := (d : ℝ) * h / (d - h)
  let t := h / (d : ℝ)
  have hq : 0 < q := div_pos (mul_pos hd0 hh0) (sub_pos.mpr hhd)
  have ht : 0 < t := div_pos hh0 hd0
  have ht' : 0 < 1 - t := sub_pos.mpr ((div_lt_one hd0).mpr hhd)
  have hqt : q * (1 - t) = h := by
    change (d : ℝ) * h / (d - h) * (1 - h / d) = h
    field_simp [hd0.ne', (sub_pos.mpr hhd).ne']
  let B := 2 * (((3 : ℝ) ^ d * h / (h - 1)) ^ (1 / h))
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨A, hA, hhedberg⟩ := exists_lintegral_rieszKernelOne_mul_enorm_le d hd hh hhd
  refine ⟨A * B ^ (1 - t), mul_pos hA (Real.rpow_pos_of_pos hB _), ?_⟩
  intro g hg
  let P := rieszLIntegralOne (fun y => |g y|)
  let M := uncenteredBallMaximal g
  let N := eLpNorm g (ENNReal.ofReal h) volume
  have hP : AEMeasurable P volume := by
    change AEMeasurable (fun x : Vec d => ∫⁻ y,
      ENNReal.ofReal (rieszKernelOne d (x - y)) * ENNReal.ofReal |g y|) volume
    simpa only [Real.enorm_eq_ofReal_abs] using
      (aemeasurable_kernel_mul_enorm hg.aestronglyMeasurable).lintegral_prod_right'
  have hM : Measurable M := measurable_uncenteredBallMaximal g
  have hnorm :
      eLpNorm (fun x => M x ^ (1 - t)) (ENNReal.ofReal q) volume =
        eLpNorm M (ENNReal.ofReal h) volume ^ (1 - t) := by
    simpa only [enorm_eq_self, ← ENNReal.ofReal_mul hq.le, hqt] using
      (eLpNorm_enorm_rpow (p := ENNReal.ofReal q) M hM.aestronglyMeasurable ht')
  have hb :
      eLpNorm P (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (A * B ^ (1 - t)) * N := by
    calc
      _ ≤ eLpNorm (fun x => (ENNReal.ofReal A * N ^ t) * M x ^ (1 - t))
          (ENNReal.ofReal q) volume := by
        apply eLpNorm_mono_enorm hP.aestronglyMeasurable
        intro x
        change P x ≤ (ENNReal.ofReal A * N ^ t) * M x ^ (1 - t)
        rw [mul_assoc, mul_comm (N ^ t)]
        simpa only [P, rieszLIntegralOne, Real.enorm_eq_ofReal_abs] using hhedberg hg x
      _ = (ENNReal.ofReal A * N ^ t) *
          eLpNorm M (ENNReal.ofReal h) volume ^ (1 - t) := by
        rw [eLpNorm_const_mul_ennreal (hM.aemeasurable.pow_const _) _ hq, hnorm]
      _ ≤ (ENNReal.ofReal A * N ^ t) * (ENNReal.ofReal B * N) ^ (1 - t) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (eLpNorm_uncenteredBallMaximal_le g hh hg) ht'.le) _
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht'.le,
          ENNReal.ofReal_rpow_of_nonneg hB.le ht'.le, ENNReal.ofReal_mul hA.le]
        rw [show (ENNReal.ofReal A * N ^ t) * (ENNReal.ofReal (B ^ (1 - t)) * N ^ (1 - t)) =
            (ENNReal.ofReal A * ENNReal.ofReal (B ^ (1 - t))) * (N ^ t * N ^ (1 - t)) by ac_rfl,
          ← ENNReal.rpow_add_of_nonneg t (1 - t) ht.le ht'.le,
          show t + (1 - t) = 1 by ring, ENNReal.rpow_one]
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top), hb⟩

/-- Strong fractional integration for EllipticRegularityLean's signed Bochner potential. The defining
integral is absolutely integrable at almost every pole. -/
theorem exists_memLp_rieszPotentialOne (d : ℕ) (hd : 2 ≤ d) {h : ℝ}
    (hh : 1 < h) (hhd : h < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, MemLp g (ENNReal.ofReal h) volume →
      (∀ᵐ x : Vec d ∂volume, Integrable (fun y => rieszKernelOne d (x - y) * g y) volume) ∧
      MemLp (rieszPotentialOne g) (ENNReal.ofReal (d * h / (d - h))) volume ∧
      eLpNorm (rieszPotentialOne g) (ENNReal.ofReal (d * h / (d - h))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal h) volume := by
  obtain ⟨C, hC, hbound⟩ := exists_memLp_rieszLIntegralOne_abs d hd hh hhd
  refine ⟨C, hC, ?_⟩
  intro g hg
  obtain ⟨hp, hb⟩ := hbound hg
  have hm := aestronglyMeasurable_rieszPotentialOne hg.aestronglyMeasurable
  have hle (x : Vec d) : ‖rieszPotentialOne g x‖ₑ ≤ rieszLIntegralOne (fun y => |g y|) x := by
    simpa only [rieszPotentialOne, rieszLIntegralOne, enorm_mul,
      Real.enorm_eq_ofReal (rieszKernelOne_nonneg _), Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (fun y => rieszKernelOne d (x - y) * g y))
  have hn := (eLpNorm_mono_enorm hm (fun x => by simpa only [enorm_eq_self] using hle x)).trans hb
  refine ⟨?_, hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top), hn⟩
  have hp0 : ENNReal.ofReal ((d : ℝ) * h / (d - h)) ≠ 0 := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have : 0 < h := zero_lt_one.trans hh
    have : 0 < (d : ℝ) - h := sub_pos.mpr hhd
    positivity
  have hf := hp.aestronglyMeasurable
  let q := (d : ℝ) * h / (d - h)
  have hq : 0 < q := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hp0)
  have hi := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top hf).mp hp
  change (∫⁻ x, ‖rieszLIntegralOne (fun y => |g y|) x‖ₑ ^ (ENNReal.ofReal q).toReal) < ⊤ at hi
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hq.le] at hi
  filter_upwards [ae_lt_top' (hf.aemeasurable.pow_const q) hi.ne] with x hx
  refine ⟨(measurable_rieszKernelOne.comp (measurable_const.sub measurable_id))
    |>.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hx' : rieszLIntegralOne (fun y => |g y|) x < ⊤ := by
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hq] at hx
    exact (lt_irrefl ⊤) hx
  simpa only [rieszLIntegralOne, enorm_mul,
    Real.enorm_eq_ofReal (rieszKernelOne_nonneg _), Real.enorm_eq_ofReal_abs] using hx'

end IsotropicDrift.Foundations.Potentials
