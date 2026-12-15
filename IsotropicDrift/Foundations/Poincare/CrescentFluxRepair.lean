/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CurrentRepair
public import IsotropicDrift.Foundations.Poincare.CrescentFlux

/-!
# Higher-integrability current repair in the exterior proof

Section 4 of an earlier version (E.4) removes one ball with a cutoff. A supported flux for the
cutoff defect restores the full weak equation. Its two ordinary norms
display the radius power used in the multigeneration argument.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {U W : Set (Vec d)}

/-- The cutoff source costs one gradient of the cutoff times the current,
plus the original scalar datum. -/
theorem eLpNormOn_cutoffSource_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hW : MeasurableSet W)
    {ζ g : Vec d → ℝ} {J : Vec d → Vec d} {L : ℝ} (hL : 0 ≤ L)
    (hg : MemLpOn W p g) (hf : MemLpOn W p (cutoffSource ζ g J))
    (hζ : ∀ x ∈ W, |ζ x| ≤ 1)
    (hDζ : ∀ x ∈ W, vecEuclideanNorm (classicalGradient ζ x) ≤ L) :
    eLpNormOn W p (cutoffSource ζ g J) ≤ eLpNormOn W p g +
      ENNReal.ofReal L * euclideanFieldELpNormOn W p J := by
  let H : Vec d → ℝ := fun x => vecEuclideanNorm (J x)
  have hle : ∀ᵐ x ∂volumeOn W, ‖cutoffSource ζ g J x‖ ≤ (fun y => |g y|) x + (L • H) x := by
    filter_upwards [ae_restrict_mem hW] with x hx
    simp only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, cutoffSource]
    calc
      _ ≤ |ζ x * g x| + |vecDot (J x) (classicalGradient ζ x)| := abs_sub _ _
      _ ≤ |g x| + L * vecEuclideanNorm (J x) := by
        rw [abs_mul, mul_comm L]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hζ x hx))
          ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hDζ x hx) (vecEuclideanNorm_nonneg _)))
  calc
    _ ≤ eLpNormOn W p ((fun x => |g x|) + L • H) :=
      eLpNorm_mono_ae_real hf.aestronglyMeasurable hle
    _ ≤ eLpNormOn W p (fun x => |g x|) + eLpNormOn W p (L • H) := eLpNorm_add_le hp
    _ = _ := by
      unfold eLpNormOn euclideanFieldELpNormOn
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hL]
      congr 1
      simp only [← Real.norm_eq_abs]
      exact eLpNorm_norm _ hg.aestronglyMeasurable

private theorem gradMemLpOn_indicator_subset {p : ℝ≥0∞}
    (hW : MeasurableSet W) (hWU : W ⊆ U) {J : Vec d → Vec d}
    (hJ : GradMemLpOn W p J) : GradMemLpOn U p (W.indicator J) := by
  intro i
  have he : (fun x => W.indicator J x i) = W.indicator (fun x => J x i) := by
    funext x
    by_cases hx : x ∈ W
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, Pi.zero_apply]
  rw [he]
  apply (memLp_indicator_iff_restrict hW).mpr
  rw [volumeOn, Measure.restrict_restrict hW, inter_eq_self_of_subset_left hWU]
  exact hJ i

/-- The scale-dependent two-norm repair on one attached or isolated crescent,
including the ambient weak pairing and the vanishing on the removed core.
The local cutoff gradient is bounded by a constant divided by the radius. -/
theorem exists_uniform_flux_repair_on_scaledPhysicalCrescent (hd : 3 ≤ d)
    {Q p h : ℝ} (hQ : 1 < Q) (K : ℝ) (hh : 2 ≤ h) (hhp : h ≤ p)
    (hgap : 1 / h - 1 / p ≤ 1 / (d : ℝ)) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * Q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U →
      ∀ (ζ g : Vec d → ℝ) (J : Vec d → Vec d),
      let W := scaledPhysicalCrescent z R T β I Q
      W ⊆ U → ContDiff ℝ (⊤ : ℕ∞) ζ → MemLpOn U ∞ ζ →
      GradMemLpOn U ∞ (classicalGradient ζ) → MemLpOn U (ENNReal.ofReal h) g →
      GradMemLpOn U (ENNReal.ofReal h) J → HasNegativeDivergenceOnH1 U J g →
      (∀ y ∈ U \ W, cutoffSource ζ g J y = 0) →
      (∀ y ∈ W, |ζ y| ≤ 1) → (∀ y ∈ W, vecEuclideanNorm (classicalGradient ζ y) ≤ L / R) →
      ∃ w : Vec d → Vec d,
        let Jnew := fun y => (1 - ζ y) • J y + W.indicator w y
        GradMemLpOn W (ENNReal.ofReal p) w ∧
        GradMemLpOn U (ENNReal.ofReal h) Jnew ∧ HasNegativeDivergenceOnH1 U Jnew g ∧
        (∀ y ∉ W, ζ y = 1 → Jnew y = 0) ∧
        euclideanFieldELpNormOn W (ENNReal.ofReal h) w +
            ENNReal.ofReal (R ^ ((d : ℝ) * (1 / h - 1 / p))) *
              euclideanFieldELpNormOn W (ENNReal.ofReal p) w ≤
          C * (euclideanFieldELpNormOn W (ENNReal.ofReal h) J +
            ENNReal.ofReal R * eLpNormOn W (ENNReal.ofReal h) g) := by
  obtain ⟨C, hC, hFlux⟩ := exists_uniform_flux_two_norms_on_scaledPhysicalCrescent hd hQ K hh hhp hgap
  refine ⟨C * max 1 (ENNReal.ofReal L), ENNReal.mul_ne_top hC (by simp),
    fun T β hT hTi hβ hsmall I z R hR U hU hUb ζ g J hWU hζ hζTop hDζTop hg hJ hD
      hS hζBound hDζBound => ?_⟩
  let W := scaledPhysicalCrescent z R T β I Q
  let H := ENNReal.ofReal h
  have hhP : (1 : ℝ≥0∞) ≤ H := ENNReal.one_le_ofReal.mpr ((by norm_num : (1 : ℝ) ≤ 2).trans hh)
  have h₂ : (2 : ℝ≥0∞) ≤ H := by simpa only [H, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
  have hHP : H ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hhp
  have hq₂ : ENNReal.ofReal (Real.conjExponent p) ≤ 2 := by
    have ht : 0 < p - 1 := by linarith
    have ht' : Real.conjExponent p ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal ht'
  have hWo := (isOpen_bounded_scaledPhysicalCrescent hQ T β z I hR).1
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let : IsFiniteMeasure (volumeOn W) :=
    isFiniteMeasure_restrict.mpr ((isOpen_bounded_scaledPhysicalCrescent hQ T β z I hR).2.measure_lt_top
      (μ := (volume : Measure (Vec d)))).ne
  have hg₂ := hg.mono_exponent h₂
  have hJ₂ : GradMemLpOn U 2 J := fun i => (hJ i).mono_exponent h₂
  have hf := memLpOn_mono hWU (memLpOn_cutoffSource hζTop hDζTop hg hJ)
  have hf₀ := meanZeroOn_cutoffSource hU hUb hWo hWU (hζ.of_le (by simp)) hg₂ hJ₂ hD hS
  obtain ⟨w, hw, hwN, hwPair⟩ := hFlux T β hT hTi hβ hsmall I z R hR hf hf₀
  have hwH : GradMemLpOn W H w := fun i => (hw i).mono_exponent hHP
  have hw₂ : GradMemLpOn W 2 w := fun i => (hwH i).mono_exponent h₂
  have hwWeak : HasNegativeDivergenceOnH1 W w (cutoffSource ζ g J) := by
    intro u
    exact hwPair
      ⟨u.toFun, u.grad, u.memL2.mono_exponent hq₂,
        fun i => (u.gradMemL2 i).mono_exponent hq₂, u.toW1pFunction.hasWeakGradient⟩
  refine ⟨w, hw, ?_, cutoff_current_add_flux hU hWo hWU hζ hζTop hDζTop hg₂ hJ₂ hw₂ hD hS hwWeak,
    ?_, hwN.trans ?_⟩
  · intro i
    have h₁ : MemLpOn U ∞ (fun y : Vec d => 1 - ζ y) := (memLp_const 1).sub hζTop
    exact (h₁.fun_mul (hJ i)).add (gradMemLpOn_indicator_subset hWo.measurableSet hWU hwH i)
  · intro y hy hζy
    simp only [hζy, sub_self, zero_smul, indicator_of_notMem hy, add_zero]
  · have hnorm := eLpNormOn_cutoffSource_le hhP hWo.measurableSet
      (div_nonneg hL hR.le) (memLpOn_mono hWU hg) hf hζBound hDζBound
    let E := euclideanFieldELpNormOn W H J
    let F := eLpNormOn W H g
    let D := max 1 (ENNReal.ofReal L)
    have hRL : ENNReal.ofReal R * ENNReal.ofReal (L / R) = ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ _ hR.ne']
    calc
      _ ≤ C * ENNReal.ofReal R * (F + ENNReal.ofReal (L / R) * E) :=
        mul_le_mul_right hnorm _
      _ = C * ((ENNReal.ofReal R) * F + (ENNReal.ofReal L) * E) := by
        rw [mul_assoc, mul_add, ← mul_assoc (ENNReal.ofReal R), hRL]
      _ ≤ C * (D * (ENNReal.ofReal R * F) + D * E) := by
        apply mul_le_mul_right
        exact add_le_add ((one_mul _).symm.trans_le (mul_le_mul_left (le_max_left _ _) _))
          (mul_le_mul_left (le_max_right _ _) _)
      _ = _ := by rw [← mul_add, ← mul_assoc, add_comm (ENNReal.ofReal R * F)]

end IsotropicDrift.Foundations.Poincare
