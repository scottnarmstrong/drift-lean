/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentGradient
public import IsotropicDrift.Foundations.Extension.ExteriorGradientBound

/-!
# Uniform (L^p) bounds for the component interpolant

Section 4 of an earlier version. Strong maximal boundedness gives the
inhomogeneous first-order Jones estimates. The value term in the
derivative estimate is weighted by inverse component size.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

/-- Strong maximal boundedness gives pointwise finiteness almost everywhere. -/
theorem ae_uncenteredBallMaximal_ne_top {d : ℕ} {f : Vec d → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, uncenteredBallMaximal f x ≠ ⊤ := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hnorm := (eLpNorm_uncenteredBallMaximal_le f hp hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hI := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top hnorm
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp₀.le] at hI
  filter_upwards [ae_lt_top ((measurable_uncenteredBallMaximal f).pow_const p) hI.ne] with x hx
  exact ((ENNReal.rpow_lt_top_iff_of_pos hp₀).mp hx).ne

/-- The real maximal representative obeys the same strong estimate
on any observation set. -/
theorem eLpNorm_uncenteredBallMaximal_toReal_le {d : ℕ} {f : Vec d → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) (S : Set (Vec d)) :
    eLpNorm (fun x => (uncenteredBallMaximal f x).toReal) (ENNReal.ofReal p) (volumeOn S) ≤
      ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hnorm : eLpNorm (fun x => (uncenteredBallMaximal f x).toReal) (ENNReal.ofReal p) volume =
      eLpNorm (uncenteredBallMaximal f) (ENNReal.ofReal p) volume := by
    have he : (fun x => ENNReal.ofReal (uncenteredBallMaximal f x).toReal) =ᵐ[volume]
        uncenteredBallMaximal f :=
      (ae_uncenteredBallMaximal_ne_top hp hf).mono fun _ hx => ENNReal.ofReal_toReal hx
    rw [← eLpNorm_congr_ae he]
    exact (eLpNorm_ofReal _ (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hnorm.trans_le (eLpNorm_uncenteredBallMaximal_le f hp hf))

/-- The inhomogeneous Jones estimates on the exterior. The constants are
uniform in the component, the Whitney covers and the data. -/
theorem exists_reflectedExtend_norm_bounds (d : ℕ) (hd : 0 < d) {A κ p : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hp : 1 < p) :
    ∃ Cv Cg Cu : ℝ≥0∞, Cv < ⊤ ∧ Cg < ⊤ ∧ Cu < ⊤ ∧
      ∀ {V : Set (Vec d)}, IsOpen V → volume V ≠ ⊤ → HasUniformPaths V A κ → Vᶜ.Nonempty →
        ∀ (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4)
          {a b : Vec d}, a ∈ V → b ∈ V → a ≠ b →
          ∃ R : {i : WE.ι // 24 * WE.side i ≤ dist a b} → WI.ι,
            (∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
              dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1) ∧
            ∀ u : W1pFunction V (ENNReal.ofReal p),
              eLpNorm (reflectedExtend WI WE (dist a b) R u.toFun)
                  (ENNReal.ofReal p) (volumeOn (closure V)ᶜ) ≤
                Cv * eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) ∧
              eLpNorm (fun x => vecEuclideanNorm
                    (classicalGradient (reflectedExtend WI WE (dist a b) R u.toFun) x))
                  (ENNReal.ofReal p) (volumeOn (closure V)ᶜ) ≤
                Cg * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) +
                  (Cu * (ENNReal.ofReal (dist a b))⁻¹) *
                    eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) := by
  obtain ⟨Cg, Cu, hCg, hCu, hR⟩ := exists_reflectedExtend_derivative_bound d hd hA hκ hκ₁
  let H := ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))
  let D := Real.sqrt (d : ℝ)
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨ENNReal.ofReal (reflectedValueConstant d κ) * H,
    ENNReal.ofReal (D * Cg) * H, ENNReal.ofReal (D * Cu) * H, ?_, ?_, ?_, ?_⟩
  all_goals try exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  intro V hV hvol hpath hVn WI WE a b ha hb hab
  obtain ⟨R, href, hgrad⟩ := hR hpath hVn WI WE ha hb hab
  refine ⟨R, href, fun u => ?_⟩
  let E := (closure V)ᶜ
  let F := reflectedExtend WI WE (dist a b) R u.toFun
  let g := fun x => vecEuclideanNorm (u.grad x)
  let f₀ := V.indicator u.toFun
  let g₀ := V.indicator g
  let U := fun x => (uncenteredBallMaximal f₀ x).toReal
  let G := fun x => (uncenteredBallMaximal g₀ x).toReal
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hne : V.Nonempty := ⟨a, ha⟩
  have hρ : 0 < dist a b := dist_pos.mpr hab
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr hvol
  let u₁ : W1pFunction V 1 := ⟨u.toFun, u.grad, u.memLp.mono_exponent hq,
    fun i => (u.gradMemLp i).mono_exponent hq, u.hasWeakGradient⟩
  have hFcont : ContinuousOn F E := by
    intro x hx
    obtain ⟨r, k, hr, hlip⟩ :=
      exists_lipschitzOnWith_reflectedExtend_near WI WE (dist a b) R u.toFun hne hx
    exact ((hlip.continuousOn x (mem_ball_self hr)).continuousAt (ball_mem_nhds x hr)).continuousWithinAt
  have hf₀ : MemLp f₀ q volume := (memLp_indicator_iff_restrict hV.measurableSet).2 u.memLp
  have hg₀ : MemLp g₀ q volume :=
    (memLp_indicator_iff_restrict hV.measurableSet).2 u.gradMemLp.memLp_vecEuclideanNorm
  have hmF : AEStronglyMeasurable F (volumeOn E) := hFcont.aestronglyMeasurable hE.measurableSet
  constructor
  · have hpt : ∀ᵐ x ∂volumeOn E, ‖F x‖ₑ ≤ ENNReal.ofReal (reflectedValueConstant d κ) *
        ‖uncenteredBallMaximal f₀ x‖ₑ := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d))) hE.measurableSet] with x hx
      rw [enorm_eq_self]
      exact enorm_reflectedExtend_le WI WE (dist a b) R hd hne hκ href
        (u.memLp.integrable hq) hx
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hmF hpt).trans ?_
    rw [mul_assoc, ← eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_uncenteredBallMaximal_le f₀ hp hf₀)) _
  · have hpt : ∀ᵐ x ∂volumeOn E, ‖vecEuclideanNorm (classicalGradient F x)‖ ≤
        (D * Cg) * G x + (D * Cu / dist a b) * U x := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d))) hE.measurableSet,
        ae_restrict_of_ae (ae_uncenteredBallMaximal_ne_top hp hf₀),
        ae_restrict_of_ae (ae_uncenteredBallMaximal_ne_top hp hg₀)] with x hx hu₀ hg₀'
      rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      apply (vecEuclideanNorm_classicalGradient_le F x).trans
      exact (mul_le_mul_of_nonneg_left (hgrad u₁ x hx hu₀ hg₀') hD).trans_eq (by
        change D * (Cg * G x + (Cu / dist a b) * U x) =
          (D * Cg) * G x + (D * Cu / dist a b) * U x
        ring)
    apply (eLpNorm_mono_ae_real (measurable_norm_classicalGradient F).aestronglyMeasurable hpt).trans
    have he : (fun x => (D * Cg) * G x + (D * Cu / dist a b) * U x) =
        (D * Cg) • G + (D * Cu / dist a b) • U := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    apply (eLpNorm_add_le hq).trans
    rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ D * Cg),
      Real.enorm_eq_ofReal (by positivity : 0 ≤ D * Cu / dist a b)]
    have hg := eLpNorm_uncenteredBallMaximal_toReal_le hp hg₀ E
    have hu := eLpNorm_uncenteredBallMaximal_toReal_le hp hf₀ E
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet] at hg hu
    change eLpNorm G q (volumeOn E) ≤ H * eLpNorm g q (volumeOn V) at hg
    change eLpNorm U q (volumeOn E) ≤ H * eLpNorm u.toFun q (volumeOn V) at hu
    change ENNReal.ofReal (D * Cg) * eLpNorm G q (volumeOn E) +
        ENNReal.ofReal (D * Cu / dist a b) * eLpNorm U q (volumeOn E) ≤
      (ENNReal.ofReal (D * Cg) * H) * eLpNorm g q (volumeOn V) +
        ((ENNReal.ofReal (D * Cu) * H) * (ENNReal.ofReal (dist a b))⁻¹) *
          eLpNorm u.toFun q (volumeOn V)
    refine add_le_add ((mul_le_mul_right hg _).trans_eq (by ac_rfl))
      ((mul_le_mul_right hu _).trans_eq ?_)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hD hCu),
      ENNReal.ofReal_inv_of_pos hρ]
    ac_rfl

end IsotropicDrift.Foundations.Extension
