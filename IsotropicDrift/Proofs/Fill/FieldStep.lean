/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularProjection
public import IsotropicDrift.Proofs.Fill.ScalarStep
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Vector updates paired with the scalar fill

The annular potential enters only where the cutoff has a nonzero
gradient. The same vector update formula can use a centered potential
for an uncut ball or an exterior-anchored potential for a cut ball.
-/

public section

open Filter Set MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem classicalGradient_eq_zero_of_fderiv_eq_zero {ξ : Vec d → ℝ} {x : Vec d}
    (h : fderiv ℝ ξ x = 0) : classicalGradient ξ x = 0 := by
  funext i
  rw [classicalGradient_apply, h]
  rfl

/-- At the bottom of the cutoff range its classical gradient is zero. -/
theorem fillGradient_eq_zero_of_cutoff_eq_zero {ξ : Vec d → ℝ} {x : Vec d}
    (hξ : ∀ y, 0 ≤ ξ y) (hx : ξ x = 0) :
    classicalGradient ξ x = 0 := by
  apply classicalGradient_eq_zero_of_fderiv_eq_zero
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => hx ▸ hξ y

/-- At the top of the cutoff range its classical gradient is zero. -/
theorem fillGradient_eq_zero_of_cutoff_eq_one {ξ : Vec d → ℝ} {x : Vec d}
    (hξ : ∀ y, ξ y ≤ 1) (hx : ξ x = 1) :
    classicalGradient ξ x = 0 := by
  apply classicalGradient_eq_zero_of_fderiv_eq_zero
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => hx ▸ hξ y

/-- A cutoff constant on an open ball has zero derivative there. -/
theorem fillGradient_eq_zero_of_eqOn {ξ : Vec d → ℝ} {B : Set (Vec d)} {x : Vec d}
    (hB : IsOpen B) (hx : x ∈ B) (hξ : ∀ y ∈ B, ξ y = ξ x) :
    classicalGradient ξ x = 0 := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ B := hB.mem_nhds hx
  have h : ξ =ᶠ[𝓝 x] fun _ => ξ x := hmem.mono hξ
  apply classicalGradient_eq_zero_of_fderiv_eq_zero
  exact h.fderiv_eq.trans (fderiv_const_apply (ξ x))

/-- Update the field using the supplied annular negative potential. -/
@[expose] noncomputable def fillFieldStep (ξ P : Vec d → ℝ) (Y : Vec d → Vec d) : Vec d → Vec d :=
  fun x => (1 - ξ x) • Y x + P x • classicalGradient ξ x

theorem fillFieldStep_eq_of_cutoff_eq_zero {ξ P : Vec d → ℝ} {Y : Vec d → Vec d} {x : Vec d}
    (hξ : ∀ y, 0 ≤ ξ y) (hx : ξ x = 0) :
    fillFieldStep ξ P Y x = Y x := by
  simp only [fillFieldStep, hx, sub_zero, one_smul,
    fillGradient_eq_zero_of_cutoff_eq_zero hξ hx, smul_zero, add_zero]

theorem fillFieldStep_eq_zero_of_cutoff_eq_one {ξ P : Vec d → ℝ} {Y : Vec d → Vec d} {x : Vec d}
    (hξ : ∀ y, ξ y ≤ 1) (hx : ξ x = 1) :
    fillFieldStep ξ P Y x = 0 := by
  simp only [fillFieldStep, hx, sub_self, zero_smul,
    fillGradient_eq_zero_of_cutoff_eq_one hξ hx, smul_zero, add_zero]

/-- The field step agrees with the weak gradient of the scalar step when
the potential coincides on the annulus where the cutoff can vary. -/
theorem fillScalarStep_weakGradient {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)]
    (hU : IsOpen U) (w : H1Function U) (m : ℝ) {ξ P : Vec d → ℝ} {L : ℝ}
    (hξ : EucLip L ξ) (hL : 0 ≤ L) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hOff : ∀ x ∉ A, classicalGradient ξ x = 0)
    (hP : P =ᵐ[volumeOn A] fun x => m - w x) :
    HasWeakGradientOn U (fillScalarStep ξ m w) (fillFieldStep ξ P w.grad) := by
  obtain ⟨v, hval, hgrad, _⟩ := fillScalarStep_h1 hU w m hξ hL hRange hξc hξU
  have hv : v.grad =ᵐ[volumeOn U] fillFieldStep ξ P w.grad := by
    have hP' := (ae_restrict_iff' hA).mp hP
    filter_upwards [ae_restrict_of_ae hP'] with x hx
    rw [hgrad, fillFieldStep]
    by_cases hm : x ∈ A
    · rw [hx hm]
    · simp only [hOff x hm, smul_zero]
  have hg := v.hasWeakGradient
  rw [hval] at hg
  exact Foundations.SobolevAdapt.hasWeakGradientOn_congr_ae hg Filter.EventuallyEq.rfl hv

/-- On the sampling annulus, the negative potential of a Sobolev gradient
is exactly the difference between the annular mean and the input. -/
theorem fillNegativePotential_gradient (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {U : Set (Vec d)}
    (hA : roundAnnulus z a b ⊆ U) (w : H1Function U) :
    (fun x => -(annularFluxPotential hd z ha hab (w.restrict (isOpen_roundAnnulus z a b) hA).gradMemL2) x) =ᵐ[
      volumeOn (roundAnnulus z a b)] fun x => integralAverage (roundAnnulus z a b) w - w x := by
  filter_upwards [annularFluxPotential_gradient hd z ha hab (w.restrict (isOpen_roundAnnulus z a b) hA)] with x hx
  rw [hx, H1Function.restrict_apply, H1Function.restrict_toFun, neg_sub]

end IsotropicDrift.Construction

end
