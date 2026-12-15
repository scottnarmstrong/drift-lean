/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularL2Step
import IsotropicDrift.Proofs.Fill.AnnularLinearity
import Mathlib.Tactic.Ring

/-!
# Linearity of the vector step

Both the centered potential and its exterior recentering respect
almost-everywhere representatives and linear combinations.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U A : Set (Vec d)}

private theorem integralAverage_congr_ae {f g : Vec d → ℝ} (h : f =ᵐ[volumeOn A] g) :
    integralAverage A f = integralAverage A g := by
  rw [integralAverage, integralAverage, integral_congr_ae h]

private theorem average_add_mul {f g : Vec d → ℝ} (hf : IntegrableOn f A)
    (hg : IntegrableOn g A) (c : ℝ) :
    integralAverage A (fun x => f x + c * g x) = integralAverage A f + c * integralAverage A g := by
  rw [integralAverage, integralAverage, integralAverage, integral_add hf (hg.const_mul c), integral_const_mul]
  ring

private theorem ae_eq_restrict_imp {f g : Vec d → ℝ} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (h : f =ᵐ[volumeOn A] g) :
    ∀ᵐ x ∂volumeOn U, x ∈ A → f x = g x := by
  apply (ae_restrict_iff' hA).mp
  rw [show (volumeOn U).restrict A = volumeOn A from Measure.restrict_restrict_of_subset hAU]
  exact h

private theorem annularNegativePotentialL2_linear (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y Z : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) (hZ : GradMemLpOn (roundAnnulus z a b) 2 Z) (c : ℝ) :
    let P := annularNegativePotentialL2 hd z ha hab
    P (Y + c • Z) =ᵐ[volumeOn (roundAnnulus z a b)] fun x => P Y x + c * P Z x := by
  dsimp only
  have hcZ : GradMemLpOn (roundAnnulus z a b) 2 (c • Z) := fun i => (hZ i).const_mul c
  have hsum : GradMemLpOn (roundAnnulus z a b) 2 (Y + c • Z) := fun i => (hY i).add (hcZ i)
  have h₁ := annularFluxPotential_add hd z ha hab hY hcZ hsum
  have h₂ := annularFluxPotential_smul hd z ha hab hZ c hcZ
  filter_upwards [h₁, h₂] with x hx hy
  simp only [annularNegativePotentialL2, dite_eq_left hsum, dite_eq_left hY, dite_eq_left hZ,
    hx, hy]
  ring

private theorem annularNegativePotentialL2_congr (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y Z : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) (hZ : GradMemLpOn (roundAnnulus z a b) 2 Z)
    (he : Y =ᵐ[volumeOn (roundAnnulus z a b)] Z) :
    annularNegativePotentialL2 hd z ha hab Y =ᵐ[volumeOn (roundAnnulus z a b)]
      annularNegativePotentialL2 hd z ha hab Z := by
  filter_upwards [annularFluxPotential_congr hd z ha hab hY hZ he] with x hx
  simp only [annularNegativePotentialL2, dite_eq_left hY, dite_eq_left hZ, hx]

/-- The vector step respects the almost-everywhere class on the data set. -/
theorem annularFillL2Step_congr (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hAU : roundAnnulus z a b ⊆ U)
    {ξ : Vec d → ℝ} (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0)
    (anchor : Option (Set (Vec d))) (hZA : ∀ E, anchor = some E → E ⊆ roundAnnulus z a b)
    {Y Z : Vec d → Vec d} (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z)
    (he : Y =ᵐ[volumeOn U] Z) :
    annularFillL2Step hd z ha hab ξ anchor Y =ᵐ[volumeOn U] annularFillL2Step hd z ha hab ξ anchor Z := by
  let A := roundAnnulus z a b
  let P := annularNegativePotentialL2 hd z ha hab
  let T := fun u => match anchor with | none => u | some E => anchoredFillPotential E u
  have hY' : GradMemLpOn A 2 Y := fun i => (hY i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hZ' : GradMemLpOn A 2 Z := fun i => (hZ i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hP := annularNegativePotentialL2_congr hd z ha hab hY' hZ'
    (ae_restrict_of_ae_restrict_of_subset hAU he)
  have hT : T (P Y) =ᵐ[volumeOn A] T (P Z) := by
    cases anchor with
    | none => exact hP
    | some E =>
      have h := integralAverage_congr_ae (ae_restrict_of_ae_restrict_of_subset (hZA E rfl) hP)
      filter_upwards [hP] with x hx
      change P Y x - integralAverage E (P Y) = P Z x - integralAverage E (P Z)
      change P Y x = P Z x at hx
      change integralAverage E (P Y) = integralAverage E (P Z) at h
      rw [hx, h]
  filter_upwards [he, ae_eq_restrict_imp (isOpen_roundAnnulus z a b).measurableSet hAU hT]
    with x hx hξ
  change fillFieldStep ξ (T (P Y)) Y x = fillFieldStep ξ (T (P Z)) Z x
  rw [fillFieldStep, fillFieldStep, hx]
  by_cases h : x ∈ A
  · rw [hξ h]
  · simp only [hOff x h, smul_zero]

/-- The vector step is linear on (L²), with or without an exterior anchor. -/
theorem annularFillL2Step_linear (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hAU : roundAnnulus z a b ⊆ U)
    {ξ : Vec d → ℝ} (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0)
    (anchor : Option (Set (Vec d))) (hZA : ∀ E, anchor = some E → E ⊆ roundAnnulus z a b)
    {Y Z : Vec d → Vec d} (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z) (c : ℝ) :
    let L := annularFillL2Step hd z ha hab ξ anchor
    L (Y + c • Z) =ᵐ[volumeOn U] L Y + c • L Z := by
  let A := roundAnnulus z a b
  let P := annularNegativePotentialL2 hd z ha hab
  let T := fun u => match anchor with | none => u | some E => anchoredFillPotential E u
  have hY' : GradMemLpOn A 2 Y := fun i => (hY i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hZ' : GradMemLpOn A 2 Z := fun i => (hZ i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hP := annularNegativePotentialL2_linear hd z ha hab hY' hZ' c
  have hT : T (P (Y + c • Z)) =ᵐ[volumeOn A] fun x => T (P Y) x + c * T (P Z) x := by
    cases anchor with
    | none => exact hP
    | some E =>
      have hEA := hZA E rfl
      have hE : volume E ≠ ⊤ := ne_top_of_le_ne_top
        (isOpenBoundedConvexDomain_euclideanBall z (ha.trans hab)).volume_lt_top.ne
        (measure_mono (hEA.trans (roundAnnulus_subset_ball z a (ha.trans hab))))
      let : IsFiniteMeasure (volumeOn E) := isFiniteMeasure_restrict.mpr hE
      have hli {G : Vec d → Vec d} (hG : GradMemLpOn A 2 G) : IntegrableOn (P G) E := by
        dsimp only [P]
        rw [annularNegativePotentialL2, dite_eq_left hG]
        exact ((annularFluxPotential hd z ha hab hG).memL2.neg.mono_measure
          (Measure.restrict_mono_set volume hEA)).integrable (by norm_num)
      have hmean := (integralAverage_congr_ae (ae_restrict_of_ae_restrict_of_subset hEA hP)).trans
        (average_add_mul (hli hY') (hli hZ') c)
      filter_upwards [hP] with x hx
      change P (Y + c • Z) x - integralAverage E (P (Y + c • Z)) =
        (P Y x - integralAverage E (P Y)) + c * (P Z x - integralAverage E (P Z))
      change P (Y + c • Z) x = P Y x + c * P Z x at hx
      change integralAverage E (P (Y + c • Z)) = _ at hmean
      rw [hx, hmean]
      ring
  filter_upwards [ae_eq_restrict_imp (isOpen_roundAnnulus z a b).measurableSet hAU hT] with x hx
  change fillFieldStep ξ (T (P (Y + c • Z))) (Y + c • Z) x =
    fillFieldStep ξ (T (P Y)) Y x + c • fillFieldStep ξ (T (P Z)) Z x
  funext i
  by_cases he : x ∈ A
  · simp only [fillFieldStep, hx he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [fillFieldStep, hOff x he, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

end IsotropicDrift.Construction

end
