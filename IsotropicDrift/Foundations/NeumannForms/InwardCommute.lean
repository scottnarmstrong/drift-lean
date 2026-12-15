/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardIBP
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Commutation of the weighted current with a derivative

For smooth compactly supported `g` and `θ`, and a continuous time weight `a` with `|a| ≤ 1` on `(0,1]`,
`C^a_i(∂_k g) = δ_{ik} A^a(g) + ∂_k C^{(1-s)a}_i(g)` (everywhere, as both sides are continuous; here
almost everywhere), from the weak identity of `InwardIBP`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

theorem weightedAffineCurrent_gradient_ae {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {θ g : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (i k : Fin d) :
    (fun x => weightedAffineCurrent a (fun z => classicalGradient g z k) θ x i) =ᵐ[volume]
      fun x => (if i = k then affineAverage (Ioc 0 1) a g θ x else 0) +
        classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i) x k := by
  classical
  have hai : IntegrableOn a (Ioc 0 1) := (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have ha'c : Continuous (fun s : ℝ => (1 - s) * a s) := (continuous_const.sub continuous_id).mul ha
  have hai' : IntegrableOn (fun s : ℝ => (1 - s) * a s) (Ioc 0 1) :=
    (ha'c.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hfsm : ContDiff ℝ (⊤ : ℕ∞) (fun z => classicalGradient g z k) :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hfc : HasCompactSupport (fun z => classicalGradient g z k) := hgc.fderiv_apply ℝ (basisVec k)
  have hU₁ : Continuous (fun x => weightedAffineCurrent a (fun z => classicalGradient g z k) θ x i) :=
    (contDiff_weightedAffineCurrent_apply ha.measurable hai hfsm hfc hθ hθc i).continuous
  have hA : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 1) a g θ) :=
    contDiff_affineAverage_Ioc ha.measurable hai hg hgc hθ hθc
  have hC' : ContDiff ℝ (⊤ : ℕ∞) (fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i) :=
    contDiff_weightedAffineCurrent_apply ha'c.measurable hai' hg hgc hθ hθc i
  have hdC' : Continuous (fun x => classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i) x k) :=
    (hC'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hU₂ : Continuous (fun x => (if i = k then affineAverage (Ioc 0 1) a g θ x else 0) +
      classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i) x k) := by
    exact (Continuous.if_const (i = k) hA.continuous continuous_const).add hdC'
  have hD : Continuous (fun x => weightedAffineCurrent a (fun z => classicalGradient g z k) θ x i -
      ((if i = k then affineAverage (Ioc 0 1) a g θ x else 0) +
        classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i) x k)) :=
    hU₁.sub hU₂
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hD.locallyIntegrable
    (fun φ hφ hφc => ?_)
  · filter_upwards [hz] with x hx
    simpa [sub_eq_zero] using hx
  · have hw := integral_weightedAffineCurrent_gradient_mul ha ha1 hθ hθc hg hgc hφ hφc i k
    set U₁ := fun x => weightedAffineCurrent a (fun z => classicalGradient g z k) θ x i with hU₁def
    set C' := fun y => weightedAffineCurrent (fun s => (1 - s) * a s) g θ y i with hC'def
    have hcp : ∀ {F : Vec d → ℝ}, Continuous F → Integrable (fun x => F x * φ x) :=
      fun hF => (hF.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := C') (g := φ)
      (v := basisVec k)
      ((hdC'.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      ((hC'.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply ℝ (basisVec k) |>.mul_left))
      ((hC'.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => hC'.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
    have hA' : ∫ x, (if i = k then affineAverage (Ioc 0 1) a g θ x else 0) * φ x =
        if i = k then ∫ x, affineAverage (Ioc 0 1) a g θ x * φ x else 0 := by
      split_ifs <;> simp
    have e : (∫ x, φ x • (U₁ x - ((if i = k then affineAverage (Ioc 0 1) a g θ x else 0) +
        classicalGradient C' x k))) =
        (∫ x, U₁ x * φ x) - ((∫ x, (if i = k then affineAverage (Ioc 0 1) a g θ x else 0) * φ x) +
          ∫ x, classicalGradient C' x k * φ x) := by
      have h1 := hcp hU₁
      have h2 := hcp (F := fun x => if i = k then affineAverage (Ioc 0 1) a g θ x else 0)
        (Continuous.if_const (i = k) hA.continuous continuous_const)
      have h3 := hcp hdC'
      have h4 : (∫ x, φ x • (U₁ x - ((if i = k then affineAverage (Ioc 0 1) a g θ x else 0) +
          classicalGradient C' x k))) = ∫ x, (U₁ x * φ x - ((if i = k then affineAverage (Ioc 0 1) a g θ x else 0) * φ x +
          classicalGradient C' x k * φ x)) := by
        congr 1
        funext x
        simp only [smul_eq_mul]
        ring
      have h23 : Integrable (fun x => (if i = k then affineAverage (Ioc 0 1) a g θ x else 0) * φ x +
          classicalGradient C' x k * φ x) := h2.add h3
      rw [h4, integral_sub h1 h23, integral_add h2 h3]
    rw [e, hA', hw]
    have : (∫ x, classicalGradient C' x k * φ x) = -∫ x, C' x * classicalGradient φ x k := by
      simp only [classicalGradient]
      linarith [hib]
    rw [this]
    ring

end IsotropicDrift.Foundations.NeumannForms
