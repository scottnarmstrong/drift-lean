/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Kernel
public import IsotropicDrift.Foundations.ExtensionCore.Oscillation
public import IsotropicDrift.Foundations.ExtensionCore.CenteredMaximal
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.Extension.ExteriorGradientBound

/-!
# Centered maximal bounds for the extension

Section 8, `e.pe.pointwise`. The derivatives are classical derivatives
at the differentiability points of the distance function, a set of full
measure in the open obstacle.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE PDE.Trudinger Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem averaging_ball_subset {E V : Set (Vec d)} {x : Vec d}
    (hne : E.Nonempty) (hx : x ∉ closure E)
    (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 4)
    (hobs : euclideanBall x (3 * cZero d * exteriorDepth E x) ⊆ V) :
    euclideanBall x (b * exteriorDepth E x) ⊆ V := by
  have ht := exteriorDepth_pos hne hx
  have hA := four_thirds_le_cZero hd
  have hApos : 0 < cZero d := by linarith only [hA]
  refine (euclideanBall_subset_of_center_norm_add_le (mul_pos hb ht)
    (mul_pos (mul_pos (by norm_num) hApos) ht) ?_).trans hobs
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
  exact mul_le_mul_of_nonneg_right (show b ≤ 3 * cZero d by linarith only [hA, hb']) ht.le

private theorem integrableOn_ball_inter {E V : Set (Vec d)} {x : Vec d} {r : ℝ}
    (hr : 0 < r) (hsub : euclideanBall x r ⊆ V)
    {u : Vec d → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : MemLp u q (volumeOn (V ∩ E))) :
    IntegrableOn u (euclideanBall x r ∩ E) := by
  let : IsFiniteMeasure (volumeOn (euclideanBall x r ∩ E)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x hr.le) (measure_mono inter_subset_left))
  exact (hu.mono_measure (Measure.restrict_mono (inter_subset_inter_left E hsub) le_rfl)).integrable hq

/-- The value estimate in Section 8, with the centered maximal function.
The observation patch may mask the data as in Section 8. -/
theorem extend_value_pointwise (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {Bs : Set (Label d)} {x : Vec d} {V : Set (Vec d)}
      {u : Vec d → ℝ},
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      x ∈ interior (obstacleSet Bs) →
      euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆ V →
      IntegrableOn u (euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ∩ (obstacleSet Bs)ᶜ) →
      ‖extend Bs u x‖ₑ ≤ C * centeredBallMaximal ((V ∩ (obstacleSet Bs)ᶜ).indicator u) x := by
  refine ⟨ENNReal.ofReal ((6 : ℝ) ^ d / θ) * (2 : ℝ≥0∞) ^ d,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (by norm_num)), ?_⟩
  intro Bs x V u hne hdens hx hsub hu
  obtain ⟨hsm, _, hb, hone, _⟩ := cutoff_properties d
  have hx' : x ∉ closure (obstacleSet Bs)ᶜ := by simpa only [closure_compl, notMem_compl_iff] using hx
  have h := enorm_exteriorFill_le_maximal hne isClosed_closure.measurableSet.compl hx'
    hsm.continuous hb hone cutoff_eq_zero hθ (fun z hz => hdens z (subset_closure hz)) hsub hu
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (uncenteredBallMaximal_le_centered _ _) _

/-- At differentiability points of the exterior depth, the gradient has the
centered maximal bound in Section 8. The exponent on the maximal function is
`2/3`. The mask permits either the global or the local observation patch. -/
theorem extend_gradient_maximal (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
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
          C * centeredBallMaximal
            (fun y => |(V ∩ (obstacleSet Bs)ᶜ).indicator (fun w => vecEuclideanNorm (u.grad w)) y| ^
              (3 / 2 : ℝ)) x ^ (2 / 3 : ℝ) := by
  obtain ⟨hsm, ⟨L, hL⟩, hb, hone, _⟩ := cutoff_properties d
  let b := ENNReal.ofReal
    (((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / (θ / (6 : ℝ) ^ d)) *
      (1 + (θ / (6 : ℝ) ^ d)⁻¹) * (6 * P)) *
    ENNReal.ofReal ((cZero d) ^ d) ^ (1 / (3 / 2 : ℝ))
  let c := ENNReal.ofReal (Real.sqrt (d : ℝ)) * b
  let D := ((2 : ℝ≥0∞) ^ d) ^ (2 / 3 : ℝ)
  have hbfin : b < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hcfin := ENNReal.mul_lt_top (a := ENNReal.ofReal (Real.sqrt (d : ℝ))) ENNReal.ofReal_lt_top hbfin
  have hDfin : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.pow_lt_top (by norm_num)).ne
  refine ⟨c * D, ENNReal.mul_lt_top hcfin hDfin, ?_⟩
  intro Bs V p hp hne hdens hclear x hx hdx hobs u
  let E := (obstacleSet Bs)ᶜ
  let t := exteriorDepth E x
  let G := fun y => vecEuclideanNorm (u.grad y)
  have hx' : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hx
  have ht : 0 < t := exteriorDepth_pos hne hx'
  have h4 := averaging_ball_subset hne hx' hd (show 0 < (4 : ℝ) by norm_num) le_rfl hobs
  have huint := integrableOn_ball_inter (mul_pos (show 0 < (4 : ℝ) by norm_num) ht) h4
    (ENNReal.one_le_ofReal.mpr (by linarith only [hp])) u.memLp
  have hG : AEStronglyMeasurable G (volumeOn (euclideanBall x (3 * cZero d * t) ∩ E)) :=
    u.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (inter_subset_inter_left E hobs) le_rfl)
  have hApos : 0 < cZero d := by linarith only [four_thirds_le_cZero hd]
  have hpoint := enorm_fderiv_exteriorFill_le_powerBallMaximal hne isClosed_closure.measurableSet.compl
    hx' hL (hsm.of_le (by simp)) hb hone cutoff_eq_zero hθ (fun z hz => hdens z (subset_closure hz))
    hdx huint (show 1 ≤ (3 / 2 : ℝ) by norm_num) hApos (mul_nonneg (by norm_num) hP)
    hobs hG (clearing_oscillation hd hne hclear hp hx' hobs u)
  have hder : ENNReal.ofReal (vecEuclideanNorm (classicalGradient (extend Bs u) x)) ≤
      c * powerBallMaximal (3 / 2) ((V ∩ E).indicator G) x := by
    refine (ENNReal.ofReal_le_ofReal (vecEuclideanNorm_classicalGradient_le _ _)).trans ?_
    change ENNReal.ofReal (Real.sqrt (d : ℝ) * ‖fderiv ℝ (extend Bs u) x‖) ≤ _
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, show c = _ * b by rfl, mul_assoc]
    exact mul_le_mul_right hpoint _
  refine hder.trans ?_
  rw [mul_assoc c D]
  apply mul_le_mul_right
  rw [powerBallMaximal, show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num]
  refine (ENNReal.rpow_le_rpow (uncenteredBallMaximal_le_centered _ _) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

end IsotropicDrift.Foundations.ExtensionCore

end
