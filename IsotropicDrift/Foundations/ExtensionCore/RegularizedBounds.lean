/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.RegularizedAverage
public import IsotropicDrift.Foundations.ExtensionCore.Oscillation
public import IsotropicDrift.Foundations.Extension.PowerMaximal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Uniform maximal estimates for positive-radius approximations -/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem integrableOn_inter_ball {E : Set (Vec d)} {x : Vec d} {r p : ℝ}
    (hr : 0 < r) (hp : 1 ≤ p) {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) (volumeOn E)) :
    IntegrableOn u (euclideanBall x r ∩ E) := by
  let : IsFiniteMeasure (volumeOn (euclideanBall x r ∩ E)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x hr.le) (measure_mono inter_subset_left))
  exact (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable
    (ENNReal.one_le_ofReal.mpr hp)

private theorem ofReal_integral_abs_le {x : Vec d} {r : ℝ} {E : Set (Vec d)}
    {u : Vec d → ℝ} (hu : IntegrableOn u (euclideanBall x r ∩ E)) :
    ENNReal.ofReal (∫ y in euclideanBall x r ∩ E, |u y|) ≤
      eLpNorm u (ENNReal.ofReal (3 / 2)) (volumeOn (euclideanBall x r ∩ E)) *
        volume (euclideanBall x r) ^ (1 / 3 : ℝ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hu.abs (Eventually.of_forall (fun y => abs_nonneg (u y)))]
  simp_rw [← Real.enorm_eq_ofReal_abs]
  rw [← eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞))
    (q := ENNReal.ofReal (3 / 2)) (ENNReal.one_le_ofReal.mpr (by norm_num)) hu.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 2 : ℝ)),
    Measure.restrict_apply_univ, show (1 - 1 / (3 / 2 : ℝ)) = 1 / 3 by norm_num] at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono inter_subset_left)
    (by norm_num)) _)

private theorem regularizedGradient_oscillation {E : Set (Vec d)} {x : Vec d} {ε : ℝ} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hε : 0 < ε)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    {L : ℝ≥0} (hL : LipschitzWith L (cutoff (d := d)))
    (hu : IntegrableOn u (euclideanBall x (4 * regularizedDepth E ε x) ∩ E)) :
    let t := regularizedDepth E ε x
    let B := euclideanBall x (4 * t)
    let c := θ / (8 : ℝ) ^ d / 2
    let D := ENNReal.ofReal ((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) * (c⁻¹ + (c ^ 2)⁻¹)) *
      (ENNReal.ofReal t)⁻¹ * (volume B)⁻¹ * volume B ^ (1 / 3 : ℝ)
    ‖fderiv ℝ (regularizedAverage E ε u) x‖ₑ ≤
      D * ⨅ a : ℝ, eLpNorm (fun y => u y - a) (ENNReal.ofReal (3 / 2)) (volumeOn (B ∩ E)) := by
  dsimp only
  let t := regularizedDepth E ε x
  let B := euclideanBall x (4 * t)
  let v := volume B
  let c := θ / (8 : ℝ) ^ d / 2
  let D := (L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) * (c⁻¹ + (c ^ 2)⁻¹)
  have ht : 0 < t := hε.trans_le (le_max_right _ _)
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hv : 0 < v.toReal := volume_euclideanBall_toReal_pos x (by positivity)
  have hvt : v ≠ ⊤ := volume_euclideanBall_ne_top x (by positivity)
  have hvz : v ≠ 0 := (volume_euclideanBall_pos x (by positivity)).ne'
  let τ := ENNReal.ofReal t
  let C := ENNReal.ofReal D * τ⁻¹ * v⁻¹ * v ^ (1 / 3 : ℝ)
  have hfin : volume (B ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hvt (measure_mono inter_subset_left)
  have hC : C ≠ ⊤ := by
    apply (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ht)))
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hvz))) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvt)).ne
  change _ ≤ C * _
  rw [ENNReal.mul_iInf (fun h => (hC h).elim)]
  refine le_iInf fun a => ?_
  obtain ⟨δ, hδ, hLip⟩ := regularizedAverage_lipschitz hne hE hε hθ hdens a hu hL
  have hLip' := norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hδ) hLip
  let I := ∫ y in B ∩ E, |u y - a|
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  change ‖fderiv ℝ (regularizedAverage E ε u) x‖ ≤ ((D / (t * v.toReal) * I).toNNReal : ℝ) at hLip'
  rw [Real.coe_toNNReal _ (by positivity)] at hLip'
  have h := ENNReal.ofReal_le_ofReal hLip'
  rw [ofReal_norm, div_eq_mul_inv, mul_inv_rev, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),
    ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_toReal hvt] at h
  have hloc := ofReal_integral_abs_le (hu.sub (integrableOn_const (C := a) hfin))
  refine h.trans ((mul_le_mul_right hloc _).trans_eq ?_)
  change ENNReal.ofReal D * (v⁻¹ * τ⁻¹) *
    (eLpNorm (fun y => u y - a) (ENNReal.ofReal (3 / 2)) (volumeOn (B ∩ E)) * v ^ (1 / 3 : ℝ)) =
      C * eLpNorm (fun y => u y - a) (ENNReal.ofReal (3 / 2)) (volumeOn (B ∩ E))
  dsimp only [C]
  ac_rfl

private theorem clearing_at_radius (hd : 3 ≤ d) {Bs : Set (Label d)} {P p : ℝ}
    (hp : 3 / 2 ≤ p)
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ w : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => w y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) w.grad)
    (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p)) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    let E := (obstacleSet Bs)ᶜ
    let B := euclideanBall x r ∩ E
    let W := euclideanBall x (cZero d * r) ∩ E
    (⨅ a : ℝ, eLpNorm (fun y => u y - a) (ENNReal.ofReal (3 / 2)) (volumeOn B)) ≤
      ENNReal.ofReal (P * r) *
        eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal (3 / 2)) (volumeOn W) := by
  intro E B W
  have hA : 0 < cZero d := by linarith only [four_thirds_le_cZero hd]
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hW : IsOpen W := (isOpen_euclideanBall _ _).inter hE
  have hq : ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_cast
  let v := u.restrict hW inter_subset_right
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x (by positivity)) (measure_mono inter_subset_left))
  let w : W1pFunction W (ENNReal.ofReal (3 / 2)) :=
    ⟨v.toFun, v.grad, v.memLp.mono_exponent (ENNReal.ofReal_le_ofReal hp),
      fun i => (v.gradMemLp i).mono_exponent (ENNReal.ofReal_le_ofReal hp), v.hasWeakGradient⟩
  have h := hclear x r hr
  rw [GoodLambda.eBall_eq_roundBall x hr, GoodLambda.eBall_eq_roundBall x (mul_pos hA hr), ← hq] at h
  exact h w

/-- Uniform bound for the derivative of each positive-radius approximation,
via clearing (ii) and the maximal function. -/
theorem regularizedAverage_fderiv_le (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ {Bs : Set (Label d)} {p : ℝ}, 3 / 2 ≤ p →
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (∀ (z : Vec d) (r : ℝ), 0 < r →
        ∀ w : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
          (⨅ a : ℝ, eLpNorm (fun y => w y - a) (3 / 2)
            (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
              ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) w.grad) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p)) (x : Vec d),
        ‖fderiv ℝ (regularizedAverage (obstacleSet Bs)ᶜ ε u) x‖ₑ ≤
          D * powerBallMaximal (3 / 2) ((obstacleSet Bs)ᶜ.indicator
            (fun y => vecEuclideanNorm (u.grad y))) x := by
  obtain ⟨_, ⟨L, hL⟩, _, _, _⟩ := cutoff_properties d
  let c := θ / (8 : ℝ) ^ d / 2
  let D := ENNReal.ofReal ((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) * (c⁻¹ + (c ^ 2)⁻¹))
  let A := ENNReal.ofReal ((cZero d) ^ d)
  let F := D * ENNReal.ofReal (P * 4) * A ^ (2 / 3 : ℝ)
  have hF : F < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨F, hF, ?_⟩
  intro Bs p hp hne hdens hclear ε hε u x
  let E := (obstacleSet Bs)ᶜ
  let t := regularizedDepth E ε x
  let τ := ENNReal.ofReal t
  let r := 4 * t
  let B := euclideanBall x r
  let B' := euclideanBall x (cZero d * r)
  let v := volume B
  let v' := volume B'
  let g := fun y => vecEuclideanNorm (u.grad y)
  let M := powerBallMaximal (3 / 2) (E.indicator g) x
  have hE : MeasurableSet E := isClosed_closure.measurableSet.compl
  have ht : 0 < t := hε.trans_le (le_max_right _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : 0 < cZero d := by linarith only [four_thirds_le_cZero hd]
  have hr' : 0 < cZero d * r := mul_pos hA hr
  have htx : τ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  have hv : v ≠ 0 := (volume_euclideanBall_pos x hr).ne'
  have hvt : v ≠ ⊤ := volume_euclideanBall_ne_top x hr.le
  have hvol : v' = A * v := by
    dsimp only [v', B', v, B, A]
    rw [volume_euclideanBall_eq_unit_mul_of_pos x hr',
      volume_euclideanBall_eq_unit_mul_of_pos x hr, mul_pow (cZero d) r,
      ENNReal.ofReal_mul (pow_nonneg hA.le _), mul_assoc]
  have hmid : eLpNorm g (ENNReal.ofReal (3 / 2)) (volumeOn (B' ∩ E)) ≤ v' ^ (2 / 3 : ℝ) * M := by
    have hx : x ∈ B' := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr', sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hr'
    have hg := u.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (inter_subset_right : B' ∩ E ⊆ E) le_rfl)
    have h := eLpNorm_restrict_le_powerBallMaximal hr' (by norm_num : (0 : ℝ) < 3 / 2) hx
      ((isOpen_euclideanBall _ _).measurableSet.inter hE) inter_subset_left inter_subset_right hg
    rwa [show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num] at h
  have hu := integrableOn_inter_ball (x := x) hr (show 1 ≤ p by linarith only [hp]) u.memLp
  have h := regularizedGradient_oscillation hne hE hε hθ hdens hL hu
  change _ ≤ (D * τ⁻¹ * v⁻¹ * v ^ (1 / 3 : ℝ)) * _ at h
  have hloc := (clearing_at_radius hd hp hclear u x hr).trans (mul_le_mul_right hmid _)
  refine h.trans ((mul_le_mul_right hloc _).trans_eq ?_)
  change (D * τ⁻¹ * v⁻¹ * v ^ (1 / 3 : ℝ)) * (ENNReal.ofReal (P * r) * (v' ^ (2 / 3 : ℝ) * M)) = F * M
  have hcoef : ENNReal.ofReal (P * r) = ENNReal.ofReal (P * 4) * τ := by
    rw [← ENNReal.ofReal_mul (by positivity), show P * r = P * 4 * t by dsimp [r]; ring]
  rw [hcoef, hvol, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hvpow : v ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ) = v := by
    rw [← ENNReal.rpow_add _ _ hv hvt, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.rpow_one]
  calc
    _ = F * M * (τ⁻¹ * τ) * (v⁻¹ * (v ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ))) := by
      dsimp only [F]
      ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel htx ENNReal.ofReal_ne_top, hvpow, ENNReal.inv_mul_cancel hv hvt, mul_one, mul_one]

end IsotropicDrift.Foundations.ExtensionCore

end
