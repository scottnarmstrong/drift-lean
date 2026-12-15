/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.RegularizedBounds
public import IsotropicDrift.Foundations.ExtensionCore.RegularizedLimit
import IsotropicDrift.Foundations.Extension.ExteriorGradientBound
import IsotropicDrift.Foundations.Extension.LocalLipschitz
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Uniform Sobolev bounds for regularized averages -/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem ae_lt_top_and_memLp_toReal {g : Vec d → ℝ≥0∞} (hg : Measurable g) {p : ℝ}
    (hp : 0 < p) (h : eLpNorm g (ENNReal.ofReal p) volume < ⊤) :
    (∀ᵐ x ∂volume, g x ≠ ⊤) ∧ MemLp (fun x => (g x).toReal) (ENNReal.ofReal p) volume := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hm := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable).mp h
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le] at hm
  have hfinite := ae_lt_top (hg.pow_const p) hm.ne
  have hae : ∀ᵐ x ∂volume, g x ≠ ⊤ := by
    filter_upwards [hfinite] with x hx
    exact ((ENNReal.rpow_lt_top_iff_of_pos hp).mp hx).ne
  refine ⟨hae, memLp_iff.mpr ?_⟩
  have hround : (fun x => ENNReal.ofReal (g x).toReal) =ᵐ[volume] g :=
    hae.mono fun _ hx => ENNReal.ofReal_toReal hx
  rw [← eLpNorm_congr_ae hround] at h
  have heq := eLpNorm_ofReal (p := ENNReal.ofReal p) (fun x => (g x).toReal)
    (ae_of_all volume fun _ => ENNReal.toReal_nonneg)
  exact heq.symm.trans_lt h

/-- For each datum, the positive-radius approximations have uniformly bounded
weak gradients and one (L^p) majorant for their values. -/
theorem regularizedAverage_uniform_w1p (hd : 3 ≤ d) {θ P p : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p)
    {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hdens : ∀ z ∈ (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ w : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => w y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) w.grad)
    (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∃ b : Vec d → ℝ, MemLp b (ENNReal.ofReal p) volume ∧
      ∀ ε > 0, ∃ w : W1pFunction univ (ENNReal.ofReal p),
        w.toFun = regularizedAverage (obstacleSet Bs)ᶜ ε u ∧
        (∀ i, eLpNorm (fun x => w.grad x i) (ENNReal.ofReal p) volume ≤ M) ∧
        ∀ᵐ x ∂volume, ‖w x‖ ≤ ‖b x‖ := by
  let E := (obstacleSet Bs)ᶜ
  let q := ENNReal.ofReal p
  have hE : MeasurableSet E := isClosed_closure.measurableSet.compl
  have hp' : 1 < p := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans_lt hp
  have hq₁ : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp'.le
  let g := E.indicator (fun x => vecEuclideanNorm (u.grad x))
  let f := E.indicator u.toFun
  have hg : MemLp g q volume :=
    (memLp_indicator_iff_restrict hE).2 u.gradMemLp.memLp_vecEuclideanNorm
  have hf : MemLp f q volume := (memLp_indicator_iff_restrict hE).2 u.memLp
  obtain ⟨D, hD, hder⟩ := regularizedAverage_fderiv_le hd hθ hP
  let G := powerBallMaximal (3 / 2) g
  let M := D * eLpNorm G q volume
  have hgM : eLpNorm G q volume < ⊤ := by
    have h := eLpNorm_powerBallMaximal_le (by norm_num : (0 : ℝ) < 3 / 2) hp hg
    exact h.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hg.eLpNorm_lt_top)
  let H := uncenteredBallMaximal f
  let c := (8 : ℝ) ^ d / θ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh := eLpNorm_uncenteredBallMaximal_le f hp' hf
  obtain ⟨hHfin, hH⟩ := ae_lt_top_and_memLp_toReal (measurable_uncenteredBallMaximal f)
    (zero_lt_one.trans hp') (hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))
  let b := fun x => c * (H x).toReal
  have hb : MemLp b q volume := hH.const_mul c
  refine ⟨M, ENNReal.mul_lt_top hD hgM, b, hb, ?_⟩
  intro ε hε
  let w := regularizedAverage E ε u
  have hlip (x : Vec d) : ∃ δ > 0, ∃ K : ℝ≥0, LipschitzOnWith K w (ball x δ) :=
    regularizedAverage_locally_lipschitz hp'.le u.memLp hne hE hε hθ hdens x
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨δ, hδ, K, hK⟩ := hlip x
    exact (hK.continuousOn x (mem_ball_self hδ)).continuousAt (ball_mem_nhds x hδ)
  have hwb : ∀ᵐ x ∂volume, ‖w x‖ ≤ ‖b x‖ := by
    filter_upwards [hHfin] with x hx
    have h := regularizedAverage_value_le hp'.le u.memLp hne hE hε hθ hdens x
    change ‖w x‖ₑ ≤ ENNReal.ofReal c * H x at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) h
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h'
    exact h'.trans (le_abs_self (b x))
  have hwm : MemLp w q volume := hb.mono hwc.aestronglyMeasurable hwb
  let gw := classicalGradient w
  have hwM (i : Fin d) : eLpNorm (fun x => gw x i) q volume ≤ M := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
      (measurable_fderiv_apply_const ℝ w (basisVec i)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (show |gw x i| ≤ ‖fderiv ℝ w x‖ by
      have hi : ‖basisVec i‖ = 1 := by simp [basisVec, Pi.norm_single]
      simpa only [gw, classicalGradient, Real.norm_eq_abs, hi, abs_one, mul_one] using
        (fderiv ℝ w x).le_opNorm (basisVec i))).trans ?_
    rw [ofReal_norm]
    exact hder hp.le hne hdens hclear hε u x
  have hgm (i : Fin d) : MemLp (fun x => gw x i) q volume :=
    memLp_iff.mpr ((hwM i).trans_lt (ENNReal.mul_lt_top hD hgM))
  have hwu : MemLp w q (volumeOn univ) := by simpa only [volumeOn, Measure.restrict_univ] using hwm
  have hgu : GradMemLpOn (univ : Set (Vec d)) q gw := fun i => by
    change MemLp _ q (volumeOn univ)
    simpa only [volumeOn, Measure.restrict_univ] using hgm i
  have hweak := hasWeakGradientOn_of_locally_lipschitz isOpen_univ
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hwu.locallyIntegrable hq₁))
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hgu i).locallyIntegrable hq₁))
    (fun x _ => by obtain ⟨δ, hδ, K, hK⟩ := hlip x; exact ⟨δ, K, hδ, hK⟩)
  exact ⟨⟨w, gw, hwu, hgu, hweak⟩, rfl, hwM, hwb⟩

end IsotropicDrift.Foundations.ExtensionCore

end
