/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.HarmonicDerivativeBounds
public import PDEFoundation.PDE.HarmonicLinfty
public import PDEFoundation.PDE.HarmonicWeylRepresentative
public import PDEFoundation.Measure.LpPower

/-! # Harmonic interior estimates

The harmonic estimates used in sections 05, 07, 09 and 12 are local estimates
with arbitrary centres. The quadratic mean here is normalized by the outer
ball volume.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- A smooth harmonic function equals its average on any strictly interior ball. -/
theorem harmonic_eq_integralAverage
    (hd : 0 < d) {U : Set (Vec d)} {v : Vec d → ℝ} {y : Vec d} {s t : ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (hharm : ∀ z ∈ U, euclideanCoordLaplacian v z = 0)
    (hs : 0 < s) (hst : s < t) (ht : euclideanBall y t ⊆ U) :
    v y = integralAverage (euclideanBall y s) v :=
  (integralAverage_euclideanBall_eq_center_of_harmonicOn hd (hv.mono ht)
    (fun z hz => hharm z (ht hz)) hs hst).symm

private theorem integralAverage_sq_subBall_le
    {v : Vec d → ℝ} {c y : Vec d} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hsub : euclideanBall y ρ ⊆ euclideanBall c R)
    (hL2 : IntegrableOn (fun z => v z ^ 2) (euclideanBall c R)) :
    integralAverage (euclideanBall y ρ) (fun z => v z ^ 2) ≤
      (R / ρ) ^ d * integralAverage (euclideanBall c R) (fun z => v z ^ 2) := by
  have hratio := volume_euclideanBall_toReal_div_eq_div_pow c y hρ hR
  have hc : 0 < (volume (euclideanBall c R)).toReal := volume_euclideanBall_toReal_pos c hR
  have hy : 0 < (volume (euclideanBall y ρ)).toReal :=
    volume_euclideanBall_toReal_pos y hρ
  have hfactor :
      (volume (euclideanBall y ρ)).toReal⁻¹ =
        (R / ρ) ^ d * (volume (euclideanBall c R)).toReal⁻¹ := by
    rw [← hratio]
    field_simp [hc.ne', hy.ne']
  rw [integralAverage, integralAverage, hfactor, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hL2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE)
    (by positivity)

/-- All coordinate derivatives on the half ball have the interior bound with
the normalized quadratic mean of the values. In particular, orders one and
two yield the gradient and Hessian estimates used in section 12. -/
theorem abs_iteratedCoordDeriv_le_on_halfBall
    (hd : 0 < d) {v : Vec d → ℝ} {c : Vec d} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall c R))
    (hharm : ∀ z ∈ euclideanBall c R, euclideanCoordLaplacian v z = 0)
    (hL2 : IntegrableOn (fun z => v z ^ 2) (euclideanBall c R))
    {y : Vec d} (hy : y ∈ euclideanBall c (R / 2))
    (m : ℕ) (hm : 1 ≤ m) (ι : Fin m → Fin d) :
    |iteratedCoordDeriv m ι v y| ≤
      (4 * harmonicKernelDerivConst d * m / R) ^ m *
        ((2 : ℝ) ^ d * Real.sqrt
          ((2 : ℝ) ^ d * integralAverage (euclideanBall c R) (fun z => v z ^ 2))) := by
  have hsub : euclideanBall y (R / 2) ⊆ euclideanBall c R := by
    apply euclideanBall_subset_of_center_norm_add_le (half_pos hR) hR
    have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hR)).mp hy
    linarith only [h]
  have hv' := hv.mono hsub
  have hh' := fun z hz => hharm z (hsub hz)
  have hM : ∀ z ∈ euclideanClosedBall y (R / 4),
      |v z| ≤ (2 : ℝ) ^ d * Real.sqrt
        ((2 : ℝ) ^ d * integralAverage (euclideanBall c R) (fun z => v z ^ 2)) := by
    intro z hz
    have hz' : z ∈ euclideanClosedBall y (R / 2 / 2) := by
      rwa [show R / 2 / 2 = R / 4 by ring]
    exact (abs_harmonic_le_pow_mul_sqrt_integralAverage_sq hd (half_pos hR)
      hv' hh' (hL2.mono_set hsub) hz').trans
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by
            have h := integralAverage_sq_subBall_le hR (half_pos hR) hsub hL2
            rwa [show R / (R / 2) = 2 by field_simp [hR.ne']] at h)) (by positivity))
  have h := abs_iteratedCoordDeriv_le_of_harmonicOn hd hv' hh'
    (show 0 < R / 4 by positivity) (by linarith only [hR]) hM m hm ι
  rwa [show harmonicKernelDerivConst d * (m : ℝ) / (R / 4) =
    4 * harmonicKernelDerivConst d * m / R by ring] at h

/-- The Euclidean gradient throughout the half ball is bounded by a
dimension-only constant times the quadratic mean divided by the radius. -/
theorem vecEuclideanNorm_gradient_le_on_halfBall
    (hd : 0 < d) {v : Vec d → ℝ} {c : Vec d} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall c R))
    (hharm : ∀ z ∈ euclideanBall c R, euclideanCoordLaplacian v z = 0)
    (hL2 : IntegrableOn (fun z => v z ^ 2) (euclideanBall c R))
    {y : Vec d} (hy : y ∈ euclideanBall c (R / 2)) :
    vecEuclideanNorm (fun i => euclideanCoordDeriv i v y) ≤
      (Real.sqrt d * (4 * harmonicKernelDerivConst d * (2 : ℝ) ^ d *
        Real.sqrt ((2 : ℝ) ^ d))) / R *
        Real.sqrt (integralAverage (euclideanBall c R) (fun z => v z ^ 2)) := by
  have hs : 0 ≤ (2 : ℝ) ^ d := by positivity
  let B := (4 * harmonicKernelDerivConst d / R) *
    ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ d *
      integralAverage (euclideanBall c R) (fun z => v z ^ 2)))
  have hB : 0 ≤ B := by
    dsimp [B]
    have := harmonicKernelDerivConst_nonneg (d := d)
    positivity
  have hnorm : ‖((fun i => euclideanCoordDeriv i v y) : Vec d)‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB]
    intro i
    simpa only [Real.norm_eq_abs, iteratedCoordDeriv, Nat.cast_one, mul_one, pow_one, B]
      using abs_iteratedCoordDeriv_le_on_halfBall hd hR hv hharm hL2 hy 1 le_rfl (fun _ => i)
  calc
    _ ≤ Real.sqrt d * B :=
      (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
        (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    _ = _ := by
      dsimp [B]
      rw [Real.sqrt_mul hs]
      ring

/-- Derivative bounds at a point with a certified interior ball. The
radius ratio accounts for the normalization of the outer quadratic mean. -/
theorem abs_iteratedCoordDeriv_le_of_buffer
    (hd : 0 < d) {v : Vec d → ℝ} {c y : Vec d} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hsub : euclideanBall y ρ ⊆ euclideanBall c R)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall c R))
    (hharm : ∀ z ∈ euclideanBall c R, euclideanCoordLaplacian v z = 0)
    (hL2 : IntegrableOn (fun z => v z ^ 2) (euclideanBall c R))
    (m : ℕ) (hm : 1 ≤ m) (ι : Fin m → Fin d) :
    |iteratedCoordDeriv m ι v y| ≤
      (4 * harmonicKernelDerivConst d * m / ρ) ^ m *
        ((2 : ℝ) ^ d * Real.sqrt
          ((2 : ℝ) ^ d * ((R / ρ) ^ d *
            integralAverage (euclideanBall c R) (fun z => v z ^ 2)))) := by
  refine (abs_iteratedCoordDeriv_le_on_halfBall hd hρ (hv.mono hsub)
    (fun z hz => hharm z (hsub hz)) (hL2.mono_set hsub)
    (center_mem_euclideanBall _ (half_pos hρ)) m hm ι).trans ?_
  have hK : 0 ≤ harmonicKernelDerivConst d := harmonicKernelDerivConst_nonneg
  have h := integralAverage_sq_subBall_le hR hρ hsub hL2
  gcongr

/-- The essential supremum form of the harmonic interior gradient estimate,
with unnormalized L² and length factor `R^(-1-d/2)`. -/
theorem exists_eLpNorm_harmonic_gradient_top_le (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R → ∀ v : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall c R) →
      (∀ z ∈ euclideanBall c R, euclideanCoordLaplacian v z = 0) →
      MemLp v 2 (volumeOn (euclideanBall c R)) →
      eLpNorm (fun x => vecEuclideanNorm (fun i => euclideanCoordDeriv i v x)) ∞
        (volumeOn (euclideanBall c (R / 2))) ≤
        ENNReal.ofReal (C * R ^ (-1 - (d : ℝ) / 2)) *
          eLpNorm v 2 (volumeOn (euclideanBall c R)) := by
  let K := Real.sqrt d * (4 * harmonicKernelDerivConst d * (2 : ℝ) ^ d *
    Real.sqrt ((2 : ℝ) ^ d))
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hV : 0 < V := volume_euclideanBall_toReal_pos 0 (by norm_num)
  have hK₀ : 0 ≤ harmonicKernelDerivConst d := harmonicKernelDerivConst_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(K + 1) * (Real.sqrt V)⁻¹, by positivity, ?_⟩
  intro c R hR v hv hh hLp
  let f := fun x => vecEuclideanNorm (fun i => euclideanCoordDeriv i v x)
  let B := euclideanBall c R
  let B' := euclideanBall c (R / 2)
  have hpow : Real.sqrt (R ^ d) = R ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le]
    congr 1
    ring
  have hmean : Real.sqrt (integralAverage B (fun z => v z ^ 2)) =
      (R ^ ((d : ℝ) / 2))⁻¹ * (Real.sqrt V)⁻¹ * (eLpNorm v 2 (volumeOn B)).toReal := by
    change Real.sqrt (integralAverage (euclideanBall c R) (fun z => v z ^ 2)) = _
    rw [integralAverage, volume_euclideanBall_toReal_eq_unit_mul_of_pos c hR]
    change Real.sqrt ((R ^ d * V)⁻¹ * ∫ x in B, v x ^ 2) = _
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq hLp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_inv, Real.sqrt_mul (by positivity),
      hpow, mul_inv]
  have hcmp (x : Vec d) (hx : x ∈ B') :
      ‖f x‖ ≤ ((K + 1) * (Real.sqrt V)⁻¹ * R ^ (-1 - (d : ℝ) / 2)) *
        (eLpNorm v 2 (volumeOn B)).toReal := by
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    calc
      _ ≤ K / R * Real.sqrt (integralAverage B (fun z => v z ^ 2)) :=
        vecEuclideanNorm_gradient_le_on_halfBall hd hR hv hh hLp.integrable_sq hx
      _ ≤ (K + 1) / R * Real.sqrt (integralAverage B (fun z => v z ^ 2)) := by gcongr; linarith
      _ = _ := by
        rw [hmean, Real.rpow_sub hR, Real.rpow_neg hR.le, Real.rpow_one]
        ring
  have hmeas : AEStronglyMeasurable f (volumeOn B') := by
    have hf : ContinuousOn f B' := by
      apply (PDE.continuous_vecEuclideanNorm (d := d)).comp_continuousOn
      apply continuousOn_pi.mpr
      intro i
      have hdi := (contDiffOn_euclideanCoordDeriv_and_harmonic
        (isOpen_euclideanBall c R) hv hh i).1
      exact hdi.continuousOn.mono (euclideanBall_mono (half_pos hR).le
        (by linarith only [hR]))
    exact hf.aestronglyMeasurable (isOpen_euclideanBall c (R / 2)).measurableSet
  have hs := eLpNormEssSup_le_of_ae_bound
    ((ae_restrict_mem (μ := volume) (isOpen_euclideanBall c (R / 2)).measurableSet).mono hcmp)
  rw [eLpNorm_exponent_top hmeas]
  refine hs.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hLp.eLpNorm_ne_top]

end IsotropicDrift.Foundations.Scaling
