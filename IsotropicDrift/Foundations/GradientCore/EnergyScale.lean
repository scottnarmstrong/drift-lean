/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Measure.ForcingScale
import PDEFoundation.Sobolev.H1.MeanEnergyTriangle

/-! # Normalized ball energy and the scale comparison -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- The normalized mean square in Section 8, expressed by
the real integral average of its nonnegative density. -/
theorem ballEnergy_eq_ofReal_average {x : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hf : IntegrableOn (fun y => vecNormSq (f y)) (eBall x r)) :
    ballEnergy f x r = ENNReal.ofReal (integralAverage (eBall x r) (fun y => vecNormSq (f y))) := by
  rw [integralAverage, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (volume_eBall_pos x hr).ne'
      (volume_eBall_ne_top x hr)), ENNReal.ofReal_toReal (volume_eBall_ne_top x hr),
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (fun _ => vecNormSq_nonneg _))]
  rfl

private theorem density_integrable {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemVectorL2On U f) : IntegrableOn (fun y => vecNormSq (f y)) U := by
  simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using
    hf.memLp_vecEuclideanNorm.integrable_sq

private theorem sqrt_energy_eq_sqrt_average {x : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hf : MemVectorL2On (eBall x r) f) :
    Real.sqrt (ballEnergy f x r).toReal =
      Real.sqrt (integralAverage (eBall x r) (fun y => vecNormSq (f y))) := by
  rw [ballEnergy_eq_ofReal_average hr (density_integrable hf), ENNReal.toReal_ofReal]
  rw [integralAverage]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => vecNormSq_nonneg _)

/-- The conversion between the normalized L² norm and e.grad.max's mean
square (Section 8). -/
theorem sqrt_energy_eq_avgLpNorm {x : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hf : MemVectorL2On (eBall x r) f) :
    Real.sqrt (ballEnergy f x r).toReal = (vecAvgLpNorm 2 (eBall x r) f).toReal := by
  let U := eBall x r
  have hF : MemLp (fun y => vecEuclideanNorm (f y)) 2 (normalizedVolumeOn U) :=
    hf.memLp_vecEuclideanNorm.smul_measure (ENNReal.inv_ne_top.mpr (volume_eBall_pos x hr).ne')
  rw [sqrt_energy_eq_sqrt_average hr hf,
    sqrt_integralAverage_vecNormSq_eq_euclideanFieldLpMeanNormOn_two hF,
    euclideanFieldLpMeanNormOn, lpMeanNormOn_eq_toReal]
  rfl

/-- Comparing nested balls by their volume ratio (Section 8). -/
theorem ballEnergy_le_dilate {x z : Vec d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hsub : eBall x r ⊆ eBall z (c * r)) (f : Vec d → Vec d) :
    ballEnergy f x r ≤ ENNReal.ofReal (c ^ d) * ballEnergy f z (c * r) := by
  have hC : ENNReal.ofReal (c ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
  have hV : volume (eBall x r) ≠ 0 := (volume_eBall_pos x hr).ne'
  unfold ballEnergy
  rw [volume_eBall_dilate x z hr hc, ← mul_assoc,
    ENNReal.mul_inv (Or.inl hC) (Or.inr hV)]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hC ENNReal.ofReal_ne_top, one_mul]
  exact mul_le_mul_right (lintegral_mono_set hsub) _

private theorem finite_ballEnergy {x : Vec d} {r : ℝ} (hr : 0 < r) {f : Vec d → Vec d}
    (hf : MemVectorL2On (eBall x r) f) : ballEnergy f x r ≠ ⊤ := by
  rw [ballEnergy_eq_ofReal_average hr (density_integrable hf)]
  exact ENNReal.ofReal_ne_top

/-- The square-root volume loss on obstructed and partial scales
(Section 8). -/
theorem sqrt_energy_le_dilate {x z : Vec d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hsub : eBall x r ⊆ eBall z (c * r)) {f : Vec d → Vec d}
    (hf : MemVectorL2On (eBall z (c * r)) f) :
    Real.sqrt (ballEnergy f x r).toReal ≤ c ^ ((d : ℝ) / 2) *
      Real.sqrt (ballEnergy f z (c * r)).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (finite_ballEnergy (mul_pos hc hr) hf)) (ballEnergy_le_dilate hr hc hsub f)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc.le d)] at h
  have hpow : Real.sqrt (c ^ d) = c ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hc.le]
    congr 1
    ring
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (pow_nonneg hc.le d), hpow])

private theorem sqrt_energy_le_of_bound {x : Vec d} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {g : Vec d → Vec d} (hbound : ∀ y ∈ eBall x r, vecEuclideanNorm (g y) ≤ M) :
    Real.sqrt (ballEnergy g x r).toReal ≤ M := by
  let U := eBall x r
  have hV₀ := (volume_eBall_pos x hr).ne'
  have hVt := volume_eBall_ne_top x hr
  have hb : ballEnergy g x r ≤ ENNReal.ofReal (M ^ 2) := by
    unfold ballEnergy
    have hi : (∫⁻ y in U, ENNReal.ofReal (vecNormSq (g y))) ≤
        ENNReal.ofReal (M ^ 2) * volume U := by
      rw [← setLIntegral_const]
      apply setLIntegral_mono' (isOpen_eBall x r).measurableSet
      intro y hy
      rw [← vecEuclideanNorm_sq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hbound y hy) 2)
    exact (mul_le_mul_right hi _).trans_eq (by
      rw [mul_comm (ENNReal.ofReal (M ^ 2)), ← mul_assoc, ENNReal.inv_mul_cancel hV₀ hVt, one_mul])
  have h := Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq hM] at h

/-- The normalized L² comparison on a smaller allowed ball in
Section 8. The bounded comparison field keeps its supremum
bound and the L² error incurs exactly the square-root volume ratio. -/
theorem sqrt_energy_le_of_comparison {x z : Vec d} {r c M : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hM : 0 ≤ M)
    (hsub : eBall x r ⊆ eBall z (c * r))
    {f g : Vec d → Vec d} (hf : MemVectorL2On (eBall z (c * r)) f)
    (hgm : AEStronglyMeasurable g (volume.restrict (eBall z (c * r))))
    (hbound : ∀ y ∈ eBall z (c * r), vecEuclideanNorm (g y) ≤ M) :
    Real.sqrt (ballEnergy f x r).toReal ≤
      M + c ^ ((d : ℝ) / 2) * Real.sqrt (ballEnergy (fun y => f y - g y) z (c * r)).toReal := by
  let U := eBall z (c * r)
  let B := eBall x r
  let E := fun y => f y - g y
  have hU := isOpen_eBall z (c * r)
  have hg : MemVectorL2On U g := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top z (mul_pos hc hr)).lt_top⟩
    intro i
    apply MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hgm) M
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with y hy
    exact (abs_apply_le_vecEuclideanNorm (g y) i).trans (hbound y hy)
  have hE : MemVectorL2On U E := fun i => (hf i).sub (hg i)
  have hμ : volume.restrict B ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
  have hgB : MemVectorL2On B g := fun i => (hg i).mono_measure hμ
  have hEB : MemVectorL2On B E := fun i => (hE i).mono_measure hμ
  have hfB : MemVectorL2On B f := fun i => (hf i).mono_measure hμ
  have htri := sqrt_integralAverage_vecNormSq_add_le hgB hEB
  have heq (y : Vec d) : g y + E y = f y := by dsimp [E]; abel
  simp_rw [heq] at htri
  rw [← sqrt_energy_eq_sqrt_average hr hfB, ← sqrt_energy_eq_sqrt_average hr hgB,
    ← sqrt_energy_eq_sqrt_average hr hEB] at htri
  exact htri.trans (add_le_add (sqrt_energy_le_of_bound hr hM (fun y hy => hbound y (hsub hy)))
    (sqrt_energy_le_dilate hr hc hsub hE))

end IsotropicDrift.Foundations.GradientCore

end
