/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyValues
public import IsotropicDrift.Foundations.DeRham.KernelLp
import IsotropicDrift.Foundations.Bogovskii.SmoothLpGraph

/-!
# Pointwise evaluation of a scalar ray component

A scalar component is a special case of the skew kernel
with data concentrated in a different coordinate.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Each scalar kernel section defines a uniformly bounded functional
on scalar (L^q) of the ball, when (q>d). -/
theorem exists_rayEvaluation_bound {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (i : Fin d) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ x ∈ euclideanBall c R, ∀ {f : Vec d → ℝ},
        MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall c R)) →
        IntegrableOn (fun z => roundHomotopyKernel θ x z i * f z) (euclideanBall c R) ∧
        ‖∫ z in euclideanBall c R, roundHomotopyKernel θ x z i * f z‖ₑ ≤
          A * eLpNorm f (ENNReal.ofReal q) (volumeOn (euclideanBall c R)) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  let U := euclideanBall c R
  have hU : MeasurableSet U := measurableSet_euclideanBall _ _
  obtain ⟨M, hMp, hM⟩ := hθc.exists_bound_iteratedFDeriv hθ 0
  have hM' (y : Vec d) : |θ y| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM 0 le_rfl y
  have hq₁ : 1 < q := by
    have h := (show (2 : ℝ) ≤ d by exact_mod_cast hd)
    linarith
  let G := DeRham.truncatedRayMajorant (d := d) (3 * R)
  have hG : MemLp G (ENNReal.ofReal (Real.conjExponent q)) volume := by
    refine DeRham.memLp_truncatedRayMajorant (by omega) (by positivity)
      (Real.HolderConjugate.conjExponent hq₁).symm.pos ?_
    rw [Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq₁)]
    linarith
  let C := ENNReal.ofReal (2 * (M * (2 * R)^2 * (4 * R)^(d - 2)))
  refine ⟨C * eLpNorm G _ volume, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top, ?_⟩
  intro x hx f hf
  let F := U.indicator f
  let J (z : Vec d) := F z • basisVec j
  have hJ (z : Vec d) : vecEuclideanNorm (J z) = |F z| := by
    simp [J, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec]
  have hFs : Function.support J ⊆ U := by
    intro z hz
    by_contra h
    exact hz (by simp [J, F, indicator_of_notMem h])
  have hF : MemLp F (ENNReal.ofReal q) volume := (memLp_indicator_iff_restrict hU).mpr hf
  have hJm : AEMeasurable J volume := hF.aestronglyMeasurable.aemeasurable.smul aemeasurable_const
  have hJL : MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal q) volume := by
    simp_rw [hJ, ← Real.norm_eq_abs]
    exact hF.norm
  obtain ⟨hI, hbound⟩ := DeRham.integrable_skewHomotopy_integrand_and_enorm_le hd hq hR hMp
    hx hθ.continuous.measurable (subset_closure.trans hθs) hM' hFs hJL hJm i j
  have hpoint (z : Vec d) : DeRham.rayKernel θ x z i * J z j - DeRham.rayKernel θ x z j * J z i =
      U.indicator (fun y => roundHomotopyKernel θ x y i * f y) z := by
    have he : DeRham.rayKernel θ x z i = roundHomotopyKernel θ x z i := rfl
    simp only [J, Pi.smul_apply, smul_eq_mul, basisVec_apply, eq_self, ite_true, ite_eq_right hj.symm,
      mul_one, mul_zero, sub_zero, he]
    by_cases hz : z ∈ U
    · simp only [F, indicator_of_mem hz]
    · simp only [F, indicator_of_notMem hz, mul_zero]
  simp_rw [hpoint] at hI
  refine ⟨(integrable_indicator_iff hU).mp hI, ?_⟩
  unfold DeRham.skewHomotopy at hbound
  simp_rw [hpoint, integral_indicator hU] at hbound
  have he : (fun z => vecEuclideanNorm (J z)) = fun z => ‖F z‖ := by
    funext z
    rw [hJ, Real.norm_eq_abs]
  rw [he, eLpNorm_norm _ hF.aestronglyMeasurable, show eLpNorm F (ENNReal.ofReal q) volume =
    eLpNorm f (ENNReal.ofReal q) (volumeOn U) from eLpNorm_indicator_eq_eLpNorm_restrict hU] at hbound
  exact hbound.trans_eq (by dsimp only [C, G]; ac_rfl)

end IsotropicDrift.Foundations.Bogovskii
