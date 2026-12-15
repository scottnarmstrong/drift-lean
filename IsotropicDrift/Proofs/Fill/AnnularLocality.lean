/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularL2Step
public import IsotropicDrift.Proofs.Fill.AnnularAdjointStep
import IsotropicDrift.Proofs.Fill.AnnularLinearity
import IsotropicDrift.Proofs.Fill.ComponentSobolev
import PDEFoundation.Sobolev.H1.Mean

/-!
# Locality of the annular field formulas

The planar geometry of the sampling set is fixed in each step.
The chosen scalar potentials respect almost-everywhere equivalence
on the annulus, including the fallback when the raw input is outside
the integrability domain.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ} {U A : Set (Vec d)}

private theorem ae_eq_restrict_imp (hA : MeasurableSet A) (hAU : A ⊆ U)
    {E : Type*} {f g : Vec d → E} (he : f =ᵐ[volumeOn A] g) :
    ∀ᵐ x ∂volumeOn U, x ∈ A → f x = g x := by
  apply (ae_restrict_iff' hA).mp
  rwa [Measure.restrict_restrict_of_subset hAU]

private theorem gradMemLp_congr {F G : Vec d → Vec d}
    (h : F =ᵐ[volumeOn A] G) (hF : GradMemLpOn A 2 F) : GradMemLpOn A 2 G :=
  fun i => MemLp.ae_eq (h.mono fun _ hx => congrArg (fun v : Vec d => v i) hx) (hF i)

private theorem annularNegativePotentialL2_ae_congr (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y Z : Vec d → Vec d}
    (he : Y =ᵐ[volumeOn (roundAnnulus z a b)] Z) :
    annularNegativePotentialL2 hd z ha hab Y =ᵐ[volumeOn (roundAnnulus z a b)]
      annularNegativePotentialL2 hd z ha hab Z := by
  classical
  by_cases hY : GradMemLpOn (roundAnnulus z a b) 2 Y
  · have hZ := gradMemLp_congr he hY
    rw [annularNegativePotentialL2, annularNegativePotentialL2, dite_eq_left hY, dite_eq_left hZ]
    exact (annularFluxPotential_congr hd z ha hab hY hZ he).mono fun x hx => congrArg Neg.neg hx
  · have hn : ¬ GradMemLpOn (roundAnnulus z a b) 2 Z := fun hZ => hY (gradMemLp_congr he.symm hZ)
    simp only [annularNegativePotentialL2, dite_eq_right hY, dite_eq_right hn, EventuallyEq.rfl]

/-- The unanchored forward field formula depends only on input in an
ambient set containing the annulus. -/
theorem annularFillL2Step_ae_local (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hAU : roundAnnulus z a b ⊆ U)
    {ξ : Vec d → ℝ} (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0)
    {Y Z : Vec d → Vec d} (he : Y =ᵐ[volumeOn U] Z) :
    annularFillL2Step hd z ha hab ξ none Y =ᵐ[volumeOn U] annularFillL2Step hd z ha hab ξ none Z := by
  have hp := annularNegativePotentialL2_ae_congr hd z ha hab
    (ae_restrict_of_ae_restrict_of_subset hAU he)
  filter_upwards [he, ae_eq_restrict_imp (isOpen_roundAnnulus ..).measurableSet hAU hp] with x hx hP
  change fillFieldStep ξ (annularNegativePotentialL2 hd z ha hab Y) Y x =
    fillFieldStep ξ (annularNegativePotentialL2 hd z ha hab Z) Z x
  rw [fillFieldStep, fillFieldStep, hx]
  by_cases hA : x ∈ roundAnnulus z a b
  · rw [hP hA]
  · simp only [hOff x hA, smul_zero]

private theorem weakSolution_scalar_congr {u : H1Function A} {f g : Vec d → ℝ}
    (hf : IsWeakSolution u f 0) (he : f =ᵐ[volumeOn A] g) : IsWeakSolution u g 0 := by
  refine ⟨MemLp.ae_eq he hf.1, hf.2.1, fun w => ?_⟩
  have h := integral_congr_ae (he.mono fun x hx => congrArg (fun t => t * w x) hx)
  rw [← h]
  exact hf.2.2 w

private theorem fillScalarNeumannGrad_ae_congr (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {f g : Vec d → ℝ}
    (he : f =ᵐ[volumeOn (roundAnnulus z a b)] g) :
    fillScalarNeumannGrad (roundAnnulus z a b) f =ᵐ[volumeOn (roundAnnulus z a b)]
      fillScalarNeumannGrad (roundAnnulus z a b) g := by
  classical
  let A := roundAnnulus z a b
  by_cases hf : ∃ u : H1Function A, IsWeakSolution u f 0
  · have hg : ∃ u : H1Function A, IsWeakSolution u g 0 :=
      ⟨hf.choose, weakSolution_scalar_congr hf.choose_spec he⟩
    rw [fillScalarNeumannGrad_eq hf, fillScalarNeumannGrad_eq hg]
    have h := (weakSolution_scalar_congr hf.choose_spec he).ae_eq_add_const_on_roundAnnulus
      hd z ha hab hg.choose_spec
    have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top
      (isOpenBoundedConvexDomain_euclideanBall z (ha.trans hab)).volume_lt_top.ne
      (measure_mono (roundAnnulus_subset_ball z a (ha.trans hab)))
    let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hfin
    let m := integralAverage A (hf.choose - hg.choose).toFun
    have hVal : hf.choose.toFun =ᵐ[volumeOn A] (hg.choose.addConst m).toFun := h
    have hg' := fillGrad_ae_eq_of_toFun_ae_eq (isOpen_roundAnnulus z a b) _ _ hVal
    exact hg'.mono fun x hx => hx.trans (H1Function.grad_addConst _ _ x)
  · have hg : ¬ ∃ u : H1Function A, IsWeakSolution u g 0 :=
      fun ⟨u, hu⟩ => hf ⟨u, weakSolution_scalar_congr hu he.symm⟩
    change fillScalarNeumannGrad A f =ᵐ[volumeOn A] fillScalarNeumannGrad A g
    simp only [fillScalarNeumannGrad, dite_eq_right hf, dite_eq_right hg, EventuallyEq.rfl]

/-- The reverse annular field formula respects the same local
almost-everywhere information as the forward formula. -/
theorem fillAnnularAdjointStep_ae_local (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hAU : roundAnnulus z a b ⊆ U)
    (ξ : Vec d → ℝ) {Y Z : Vec d → Vec d} (he : Y =ᵐ[volumeOn U] Z) :
    fillAnnularAdjointStep (roundAnnulus z a b) ξ Y =ᵐ[volumeOn U]
      fillAnnularAdjointStep (roundAnnulus z a b) ξ Z := by
  let A := roundAnnulus z a b
  let g := fun V => fillAdjointSource ξ V
  let f := fun V x => g V x - integralAverage A (g V)
  have hg : g Y =ᵐ[volumeOn A] g Z :=
    (ae_restrict_of_ae_restrict_of_subset hAU he).mono fun x hx => congrArg (vecDot (classicalGradient ξ x)) hx
  have hm : integralAverage A (g Y) = integralAverage A (g Z) := integralAverage_congr_ae hg
  have hf : f Y =ᵐ[volumeOn A] f Z := by
    filter_upwards [hg] with x hx
    change g Y x - integralAverage A (g Y) = g Z x - integralAverage A (g Z)
    rw [hx, hm]
  have hV := fillScalarNeumannGrad_ae_congr hd z ha hab hf
  filter_upwards [he, ae_eq_restrict_imp (isOpen_roundAnnulus ..).measurableSet hAU hV] with x hx hV
  change (1 - ξ x) • Y x - A.indicator (fillScalarNeumannGrad A (f Y)) x =
    (1 - ξ x) • Z x - A.indicator (fillScalarNeumannGrad A (f Z)) x
  rw [hx]
  by_cases hm : x ∈ A
  · rw [indicator_of_mem hm, indicator_of_mem hm, hV hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm]

end IsotropicDrift.Construction

end
