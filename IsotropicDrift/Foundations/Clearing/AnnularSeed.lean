/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
import IsotropicDrift.Foundations.Clearing.RemovalPairing
public import IsotropicDrift.Foundations.Neumann.Round
import IsotropicDrift.Foundations.Clearing.RoundScalarTools
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.AffineVolume
import PDEFoundation.PDE.DirichletGradientConvergence

/-! # The scalar annular seed for clearing, part (i) -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann Poincare

variable {d : ℕ}

private theorem avgLpNorm_eq_inv_rpow {U : Set (Vec d)} (hfin : volume U ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    ∀ f : Vec d → ℝ, avgLpNorm (ENNReal.ofReal p) U f =
      volume U ^ (-(1 / p)) * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  intro f
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hfin, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg]

/-- The seed current of Section 8 on any fixed-ratio
annulus. The annulus in the paper has inner radius 1.10 times the
macroscopic radius and ratio 1.60/1.10. The formula is the zero extension
of the gradient and the bound uses ordinary whole-space norms. -/
theorem exists_clearing_annular_seed (hd : 3 ≤ d) {Q : ℝ} (hQ : 1 < Q) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let A := Neumann.roundAnnulus z (R * 1) (R * Q)
      ∀ f : Vec d → ℝ, MemLpOn A (ENNReal.ofReal (2 * (d : ℝ))) f → MeanZeroOn A f →
        ∃ u : H1Function A, MeanZeroOn A u ∧ IsWeakSolution u f 0 ∧
          let G := A.indicator u.grad
          Function.support G ⊆ A ∧ DeRham.has_divergence G (-(A.indicator f)) ∧
          GradMemLpOn univ (ENNReal.ofReal (4 * (d : ℝ))) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal (4 * (d : ℝ))) volume ≤
            C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) *
              eLpNorm (A.indicator f) (ENNReal.ofReal (2 * (d : ℝ))) volume := by
  let s : ℝ := 2 * d
  let t : ℝ := 4 * d
  have hd₀ : 0 < d := by omega
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hs : 2 ≤ s := by dsimp [s]; linarith only [hd₃]
  have ht : 2 ≤ t := by dsimp [t]; linarith only [hd₃]
  have hs₀ : 0 < s := by positivity
  have ht₀ : 0 < t := by positivity
  have he : 1 / s - 1 / t = 1 / (4 * (d : ℝ)) := by
    dsimp [s, t]
    field_simp
    ring
  have hdif : 1 / s - 1 / t ≤ 1 / (d : ℝ) := by
    rw [he]
    exact one_div_le_one_div_of_le hdp (by linarith)
  obtain ⟨C, hC, hSolve⟩ := exists_round_shell_scalar_neumann hd hQ
    (show 1 < s by linarith only [hs]) ht hdif
  let V := volume (IsotropicDrift.Foundations.roundAnnulus (0 : Vec d) 1 Q)
  have hV₀ : V ≠ 0 := (IsotropicDrift.Foundations.volume_roundAnnulus_pos hd₀ _ zero_le_one hQ).ne'
  have hVt : V ≠ ∞ := (IsotropicDrift.Foundations.volume_roundAnnulus_lt_top _ _
    (zero_le_one.trans hQ.le)).ne
  let e : ℝ := 1 / t - 1 / s
  refine ⟨C * V ^ e, ENNReal.mul_lt_top hC (ENNReal.rpow_ne_top_of_ne_zero hV₀ hVt).lt_top, ?_⟩
  intro z R hR A f hf hf₀
  have hRQ := mul_pos hR (zero_lt_one.trans hQ)
  have hRA : A = IsotropicDrift.Foundations.roundAnnulus z R (R * Q) := by
    change Neumann.roundAnnulus z (R * 1) (R * Q) = _
    rw [mul_one, Neumann.roundAnnulus_eq_ball_sdiff_closedBall z hR.le hRQ]
    rfl
  have hAopen : IsOpen A := Neumann.isOpen_roundAnnulus z _ _
  have hAfin : volume A ≠ ∞ := by
    rw [hRA]
    exact (IsotropicDrift.Foundations.volume_roundAnnulus_lt_top _ _ hRQ.le).ne
  have hA₀ : volume A ≠ 0 := by
    rw [hRA]
    exact (IsotropicDrift.Foundations.volume_roundAnnulus_pos hd₀ z hR.le
      (lt_mul_of_one_lt_right hR hQ)).ne'
  let _ : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hAfin
  have hs₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs
  obtain ⟨u, hu₀, hu, hg, hn⟩ := hSolve z R hR f hf hf₀
  have hWeak : IsWeakSolution u f 0 :=
    ⟨hf.mono_exponent hs₂, fun _ => MemLp.zero,
      fun v => by simpa only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, add_zero] using hu v⟩
  let G := A.indicator u.grad
  refine ⟨u, hu₀, hWeak, support_indicator_subset, ?_, ?_, ?_⟩
  · apply has_divergence_of_hasNegativeDivergenceOnH1_univ
    intro v
    have h := hWeak.zeroExtension_identity hAopen (subset_univ A) v
    simpa only [Pi.zero_apply, sub_zero] using h
  · intro i
    have heq : (fun x => G x i) = A.indicator (fun x => u.grad x i) := by
      funext x
      by_cases hx : x ∈ A
      · rw [show G x = u.grad x from indicator_of_mem hx _, indicator_of_mem hx]
      · rw [show G x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx, Pi.zero_apply]
    rw [heq]
    exact ((memLp_indicator_iff_restrict hAopen.measurableSet).mpr (hg i)).restrict univ
  · let a := volume A
    have hG : (fun x => vecEuclideanNorm (G x)) = A.indicator (fun x => vecEuclideanNorm (u.grad x)) := by
      funext x
      by_cases hx : x ∈ A
      · rw [show G x = u.grad x from indicator_of_mem hx _, indicator_of_mem hx]
      · rw [show G x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx,
          vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [hG, eLpNorm_indicator_eq_eLpNorm_restrict hAopen.measurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hAopen.measurableSet]
    rw [avgLpNorm_eq_inv_rpow hAfin ht₀, avgLpNorm_eq_inv_rpow hAfin hs₀] at hn
    have hOne : a ^ (1 / t) * a ^ (-(1 / t)) = 1 := by
      rw [← ENNReal.rpow_add _ _ hA₀ hAfin, add_neg_cancel, ENNReal.rpow_zero]
    have hScale : a ^ e = (ENNReal.ofReal R) ^ (-(1 / 4 : ℝ)) * V ^ e := by
      have hvol : a = ENNReal.ofReal (R ^ d) * V := by
        dsimp only [a]
        rw [hRA, IsotropicDrift.Foundations.roundAnnulus_eq_translate_dilate z hR,
          mul_div_cancel_left₀ _ hR.ne', volume_translateSet_eq, volume_smul_set_of_nonneg hR.le]
      rw [hvol, ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hR d)) hV₀ e,
        ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      rw [show (d : ℝ) * e = -(1 / 4 : ℝ) by dsimp only [e]; rw [← neg_sub, he]; field_simp]
    have hPower : ENNReal.ofReal R * (ENNReal.ofReal R) ^ (-(1 / 4 : ℝ)) =
        ENNReal.ofReal (R ^ (3 / 4 : ℝ)) := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (ENNReal.ofReal R)]
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top,
        show (1 : ℝ) + -(1 / 4) = 3 / 4 by norm_num, ENNReal.ofReal_rpow_of_nonneg hR.le (by norm_num)]
    calc
      _ = a ^ (1 / t) * (a ^ (-(1 / t)) * eLpNorm (fun x => vecEuclideanNorm (u.grad x))
          (ENNReal.ofReal t) (volumeOn A)) := by rw [← mul_assoc, hOne, one_mul]
      _ ≤ a ^ (1 / t) * (C * ENNReal.ofReal R *
          (a ^ (-(1 / s)) * eLpNorm f (ENNReal.ofReal s) (volumeOn A))) :=
        mul_le_mul_right hn _
      _ = C * ENNReal.ofReal R * (a ^ e * eLpNorm f (ENNReal.ofReal s) (volumeOn A)) := by
        rw [show e = 1 / t + -(1 / s) by rfl, ENNReal.rpow_add _ _ hA₀ hAfin]
        ac_rfl
      _ = _ := by
        rw [hScale]
        rw [show C * ENNReal.ofReal R * ((ENNReal.ofReal R ^ (-(1 / 4 : ℝ)) * V ^ e) *
          eLpNorm f (ENNReal.ofReal s) (volumeOn A)) =
          C * V ^ e * (ENNReal.ofReal R * (ENNReal.ofReal R) ^ (-(1 / 4 : ℝ))) *
            eLpNorm f (ENNReal.ofReal s) (volumeOn A) by ac_rfl, hPower]

end IsotropicDrift.Foundations.Clearing
