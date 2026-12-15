/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardCommute
public import IsotropicDrift.Foundations.NeumannForms.InwardDuality
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLp
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2

/-!
# The `L^{q'}` bounds behind the Sobolev estimate for the inward operator

On the unit ball, with `q = 2d` and `q' = q/(q-1)`: the Hölder pairing, and the uniform bound
`‖∂_k C^{(1-s)a}_i g‖_{q'} ≤ B ‖g‖_{q'}` of the Bogovskiĭ library for the weighted affine current.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- Hölder pairing on a finite measure space, in real form. -/
theorem abs_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 1 < q) {f h : α → ℝ} (hf : MemLp f (ENNReal.ofReal q) μ)
    (hh : MemLp h (ENNReal.ofReal (Real.conjExponent q)) μ) :
    |∫ x, f x * h x ∂μ| ≤ (eLpNorm f (ENNReal.ofReal q) μ).toReal *
      (eLpNorm h (ENNReal.ofReal (Real.conjExponent q)) μ).toReal := by
  have hconj := Real.HolderConjugate.conjExponent hq
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal (Real.conjExponent q)) :=
    hconj.ennrealOfReal
  have hfh : AEStronglyMeasurable (fun x => f x • h x) μ :=
    hf.aestronglyMeasurable.smul hh.aestronglyMeasurable
  have h1 : ‖∫ x, f x * h x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal q) μ *
      eLpNorm h (ENNReal.ofReal (Real.conjExponent q)) μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h2 := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (Real.conjExponent q))
      (q := ENNReal.ofReal q) (r := 1) hh.aestronglyMeasurable hf.aestronglyMeasurable
    have h3 : (∫⁻ x, ‖f x * h x‖ₑ ∂μ) = eLpNorm (h • f) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (hh.aestronglyMeasurable.smul hf.aestronglyMeasurable)]
      congr 1
      funext x
      simp [mul_comm]
    rw [h3, mul_comm (eLpNorm f _ μ)]
    exact h2
  have hne : eLpNorm f (ENNReal.ofReal q) μ * eLpNorm h (ENNReal.ofReal (Real.conjExponent q)) μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hh.eLpNorm_ne_top
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hne).mp (by rwa [← ofReal_norm] at h1)
  rw [ENNReal.toReal_mul] at h3
  simpa only [Real.norm_eq_abs] using h3

theorem conjExponent_two_mul_ne_two (hd : 2 ≤ d) : Real.conjExponent (2 * (d : ℝ)) ≠ 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.conjExponent]
  intro h
  rw [div_eq_iff (by linarith)] at h
  linarith

/-- The gradient of the weighted current with weight `(1-s)(1-s)^{d-2}` is bounded in `L^{q'}` by the
Bogovskiĭ library; paired with `f ∈ L^q`. -/
theorem abs_integral_mul_gradient_current_le (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (i k : Fin d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f g : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ euclideanBall (0 : Vec d) 1 →
      Integrable (fun x => f x * classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) g θ y i) x k)
        (volumeOn (euclideanBall (0 : Vec d) 1)) ∧
      |∫ x in euclideanBall (0 : Vec d) 1, f x * classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) g θ y i) x k| ≤
        C₁ * (eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1))).toReal *
          (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d)))
            (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hconj := Real.HolderConjugate.conjExponent hq1
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hUM : ∀ x ∈ B, ∀ j, |x j| ≤ 1 := fun x hx j => by
    have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hx
    rw [sub_zero] at hx'
    exact (abs_apply_le_vecEuclideanNorm x j).trans hx'.le
  obtain ⟨L, hL, hbound⟩ := exists_eLpNorm_classicalGradient_weightedAffineCurrent_le (d := d)
    (by omega) hBm (M := 1) zero_le_one hUM (p := Real.conjExponent (2 * d)) hconj.symm.lt
    (conjExponent_two_mul_ne_two hd) hθ hθc hθs i k
  refine ⟨L.toReal, ENNReal.toReal_nonneg, fun {f g} hf hg hgc hgs => ?_⟩
  set a' : ℝ → ℝ := fun s => (1 - s) * inwardTime d s with ha'
  have hac : Continuous (inwardTime d) := continuous_inwardTime d
  have ha'c : Continuous a' := (continuous_const.sub continuous_id).mul hac
  have ha'1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a' s| ≤ 1 := fun s hs => by
    simp only [ha', abs_mul]
    have : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |1 - s| * |inwardTime d s| ≤ 1 * 1 :=
          mul_le_mul this (abs_inwardTime_le d s hs) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb := hbound ha'c.measurable ha'1 hg hgc hgs
  have hai' : IntegrableOn a' (Ioc 0 1) :=
    (ha'c.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hC' : ContDiff ℝ (⊤ : ℕ∞) (fun y => weightedAffineCurrent a' g θ y i) :=
    contDiff_weightedAffineCurrent_apply ha'c.measurable hai' hg hgc hθ hθc i
  have hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport g, segment ℝ y z ⊆ B := fun y hy z hz =>
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).convex.segment_subset
      (hθs hy) (hgs hz)
  have hC'c := (hasCompactSupport_weightedAffineCurrent_apply_of_segments a' hgc hθc hseg i).1
  have hhc : HasCompactSupport (fun x => classicalGradient
      (fun y => weightedAffineCurrent a' g θ y i) x k) := hC'c.fderiv_apply ℝ (basisVec k)
  have hhcont : Continuous (fun x => classicalGradient
      (fun y => weightedAffineCurrent a' g θ y i) x k) :=
    (hC'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  have hh : MemLp (fun x => classicalGradient (fun y => weightedAffineCurrent a' g θ y i) x k)
      (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B) :=
    hhcont.memLp_of_hasCompactSupport hhc
  have h1 := abs_integral_mul_le_eLpNorm (μ := volumeOn B) hq1 hf hh
  have : ENNReal.HolderConjugate (ENNReal.ofReal (2 * (d : ℝ)))
      (ENNReal.ofReal (Real.conjExponent (2 * d))) := hconj.ennrealOfReal
  refine ⟨hf.integrable_mul hh, h1.trans ?_⟩
  have h2 : (eLpNorm (fun x => classicalGradient (fun y => weightedAffineCurrent a' g θ y i) x k)
      (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal ≤
      L.toReal * (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hL (hg.continuous.memLp_of_hasCompactSupport hgc
      (p := ENNReal.ofReal (Real.conjExponent (2 * d))) (μ := volumeOn B)).eLpNorm_ne_top) hb
  calc _ ≤ (eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn B)).toReal *
        (L.toReal * (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal) :=
        mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
    _ = _ := by ring

end IsotropicDrift.Foundations.NeumannForms
