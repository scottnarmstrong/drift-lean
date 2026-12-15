/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Pointwise
import IsotropicDrift.Foundations.Extension.ExteriorGradientBound

/-!
# Local (L^{3/2}) bound for the extension gradient

This is the first inequality of `e.pe.pointwise` at Section 8. The
right-hand norm uses the unnormalized restricted volume.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem integral_oscillation_le {S B : Set (Vec d)} (hSB : S ⊆ B)
    {u : Vec d → ℝ} (hu : IntegrableOn u S) :
    ENNReal.ofReal (∫ y in S, |u y|) ≤
      eLpNorm u (ENNReal.ofReal (3 / 2)) (volumeOn S) * volume B ^ (1 / 3 : ℝ) := by
  have hs : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := ENNReal.one_le_ofReal.mpr (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hu.abs (Eventually.of_forall (fun y => abs_nonneg (u y)))]
  simp_rw [← Real.enorm_eq_ofReal_abs]
  rw [← eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs hu.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 2 : ℝ)),
    Measure.restrict_apply_univ, show (1 - 1 / (3 / 2 : ℝ)) = 1 / 3 by norm_num] at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hSB) (by norm_num)) _)

private theorem inverse_ball_volume_power (d : ℕ) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    (volume (euclideanBall x (3 * t)))⁻¹ * volume (euclideanBall x (3 * t)) ^ (1 / 3 : ℝ) =
      (volume (euclideanBall (0 : Vec d) 3)) ^ (-(2 / 3 : ℝ)) *
        (ENNReal.ofReal t ^ (2 * (d : ℝ) / 3))⁻¹ := by
  let B := volume (euclideanBall x (3 * t))
  let U := volume (euclideanBall (0 : Vec d) 3)
  let T := ENNReal.ofReal t
  have ht' : 0 < 3 * t := by positivity
  have hB₀ : B ≠ 0 := (volume_euclideanBall_pos x ht').ne'
  have hBt : B ≠ ⊤ := volume_euclideanBall_ne_top x ht'.le
  have hvol : B = U * T ^ d := by
    dsimp only [B, U, T]
    rw [volume_euclideanBall_eq_unit_mul_of_pos _ ht',
      volume_euclideanBall_eq_unit_mul_of_pos _ (by norm_num : (0 : ℝ) < 3), mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht.le]
    ac_rfl
  change B⁻¹ * B ^ (1 / 3 : ℝ) = U ^ (-(2 / 3 : ℝ)) * (T ^ (2 * (d : ℝ) / 3))⁻¹
  rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hB₀ hBt,
    show (-1 : ℝ) + 1 / 3 = -(2 / 3) by norm_num, hvol,
    ENNReal.mul_rpow_of_ne_top (volume_euclideanBall_ne_top _ (by norm_num))
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg]
  congr 2
  ring

/-- The local gradient in Section 8 is bounded by (C/t^{2d/3}) times
the plain (L^{3/2}) norm over the dilated exterior ball. -/
theorem extend_gradient_local (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {Bs : Set (Label d)} {V : Set (Vec d)} {p : ℝ},
      3 / 2 ≤ p →
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (∀ (z : Vec d) (r : ℝ), 0 < r →
        ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
          (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
            (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
              ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
      ∀ {x : Vec d}, x ∈ interior (obstacleSet Bs) →
      DifferentiableAt ℝ (exteriorDepth (obstacleSet Bs)ᶜ) x →
      euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆ V →
      ∀ u : W1pFunction (V ∩ (obstacleSet Bs)ᶜ) (ENNReal.ofReal p),
        ENNReal.ofReal (vecEuclideanNorm (classicalGradient (extend Bs u) x)) ≤
          C * (ENNReal.ofReal (exteriorDepth (obstacleSet Bs)ᶜ x) ^ (2 * (d : ℝ) / 3))⁻¹ *
            eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal (3 / 2))
              (volumeOn (euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ∩
                (obstacleSet Bs)ᶜ)) := by
  obtain ⟨hsm, ⟨L, hL⟩, hb, hone, _⟩ := cutoff_properties d
  let θ' := θ / (6 : ℝ) ^ d
  let c := (L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / θ' * (1 + θ'⁻¹)
  let U := volume (euclideanBall (0 : Vec d) 3)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hUfin : U ^ (-(2 / 3 : ℝ)) < ⊤ :=
    (ENNReal.rpow_ne_top_of_ne_zero (volume_euclideanBall_pos _ (by norm_num)).ne'
      (volume_euclideanBall_ne_top _ (by norm_num))).lt_top
  let C := ENNReal.ofReal (Real.sqrt (d : ℝ) * c) * ENNReal.ofReal (6 * P) * U ^ (-(2 / 3 : ℝ))
  refine ⟨C, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    hUfin, ?_⟩
  intro Bs V p hp hne hdens hclear x hx hdx hobs u
  let E := (obstacleSet Bs)ᶜ
  let t := exteriorDepth E x
  let B := euclideanBall x (3 * t)
  let S := B ∩ E
  let v := volume B
  let τ := ENNReal.ofReal t
  have hx' : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hx
  have ht : 0 < t := exteriorDepth_pos hne hx'
  have hA := four_thirds_le_cZero hd
  have hA' : 0 < cZero d := by linarith only [hA]
  have h34 : B ⊆ euclideanBall x (4 * t) := by
    apply euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    linarith only [ht]
  have h4 : euclideanBall x (4 * t) ⊆ V := by
    refine (euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity) ?_).trans hobs
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA] : 4 ≤ 3 * cZero d) ht.le
  have hvt : v ≠ ⊤ := volume_euclideanBall_ne_top x (by positivity)
  have hv : 0 < v.toReal := volume_euclideanBall_toReal_pos x (by positivity)
  have huint : IntegrableOn u.toFun (euclideanBall x (4 * t) ∩ E) := by
    let : IsFiniteMeasure (volumeOn (euclideanBall x (4 * t) ∩ E)) :=
      isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
        (volume_euclideanBall_ne_top x (by positivity)) (measure_mono inter_subset_left))
    exact (u.memLp.mono_measure (Measure.restrict_mono (inter_subset_inter_left E h4) le_rfl)).integrable
      (ENNReal.one_le_ofReal.mpr (by linarith only [hp]))
  obtain ⟨a, ha⟩ := clearing_oscillation hd hne hclear hp hx' hobs u
  have hint : IntegrableOn (fun y => u y - a) S :=
    (huint.mono_set (inter_subset_inter_left E h34)).sub
      (integrableOn_const (ne_top_of_le_ne_top hvt (measure_mono inter_subset_left)))
  have hD := (norm_fderiv_exteriorFill_le a hne isClosed_closure.measurableSet.compl hx' hL
    (hsm.of_le (by simp)) hb hone cutoff_eq_zero hθ (fun z hz => hdens z (subset_closure hz)) hdx huint).2
  have heq : ((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t) / (θ' * v.toReal) * (1 + θ'⁻¹) =
      c * t⁻¹ * v.toReal⁻¹ := by dsimp only [c]; ring
  have hpoint : ENNReal.ofReal (vecEuclideanNorm (classicalGradient (extend Bs u) x)) ≤
      ENNReal.ofReal (Real.sqrt (d : ℝ) * c) * τ⁻¹ * v⁻¹ * ENNReal.ofReal (∫ y in S, |u y - a|) := by
    refine (ENNReal.ofReal_le_ofReal (vecEuclideanNorm_classicalGradient_le _ _)).trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
    have hDd := ENNReal.ofReal_le_ofReal hD
    rw [heq, ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_inv_of_pos hv,
      ENNReal.ofReal_toReal hvt] at hDd
    change ‖fderiv ℝ (extend Bs u) x‖ₑ ≤
      ENNReal.ofReal c * τ⁻¹ * v⁻¹ * ENNReal.ofReal (∫ y in S, |u y - a|) at hDd
    have h := mul_le_mul_right hDd (ENNReal.ofReal (Real.sqrt (d : ℝ)))
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simpa only [mul_assoc] using h
  let N := eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal (3 / 2))
    (volumeOn (euclideanBall x (3 * cZero d * t) ∩ E))
  have hJ := (integral_oscillation_le (B := B) inter_subset_left hint).trans
    (mul_le_mul_left ha (v ^ (1 / 3 : ℝ)))
  change ENNReal.ofReal (∫ y in S, |u y - a|) ≤ ENNReal.ofReal (6 * P * t) * N * v ^ (1 / 3 : ℝ) at hJ
  refine hpoint.trans ((mul_le_mul_right hJ _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (show 0 ≤ 6 * P by positivity)]
  have hτ : τ⁻¹ * τ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ht)
    ENNReal.ofReal_ne_top
  have hν := inverse_ball_volume_power d x ht
  change v⁻¹ * v ^ (1 / 3 : ℝ) = U ^ (-(2 / 3 : ℝ)) * (τ ^ (2 * (d : ℝ) / 3))⁻¹ at hν
  change _ = C * (τ ^ (2 * (d : ℝ) / 3))⁻¹ * N
  calc
    _ = (ENNReal.ofReal (Real.sqrt (d : ℝ) * c) * ENNReal.ofReal (6 * P)) *
        (τ⁻¹ * τ) * (v⁻¹ * v ^ (1 / 3 : ℝ)) * N := by
      change ENNReal.ofReal (Real.sqrt (d : ℝ) * c) * τ⁻¹ * v⁻¹ *
        (ENNReal.ofReal (6 * P) * τ * N * v ^ (1 / 3 : ℝ)) = _
      ac_rfl
    _ = _ := by rw [hτ, mul_one, hν, ← mul_assoc]

end IsotropicDrift.Foundations.ExtensionCore

end
