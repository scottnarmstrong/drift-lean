/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularEnergy
public import IsotropicDrift.Proofs.Fill.FieldNorm
public import IsotropicDrift.Proofs.Fill.CutAnchoring
import IsotropicDrift.Proofs.Fill.AnnularLinearity
import PDEFoundation.Sobolev.H1.Algebra
import Mathlib.Tactic.Ring

/-!
# The square-integrable annular fill step

The same negative Neumann potential handles the interior step and the
exterior-anchored step. The vector update agrees with the appropriate
scalar interpolation on gradient input.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The negative mean-zero Neumann potential on its square-integrable domain.
The function representative is extended to other inputs by zero. -/
@[expose] noncomputable def annularNegativePotentialL2 (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (Y : Vec d → Vec d) : Vec d → ℝ :=
  open scoped Classical in
  if hY : GradMemLpOn (roundAnnulus z a b) 2 Y then
    fun x => -(annularFluxPotential hd z ha hab hY) x
  else 0

private theorem annularNegativePotentialL2_eq (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) :
    annularNegativePotentialL2 hd z ha hab Y = fun x => -(annularFluxPotential hd z ha hab hY) x := by
  rw [annularNegativePotentialL2, dite_eq_left hY]

/-- The square-integrable potential is zero on the annulus when the input
vanishes there almost everywhere. -/
theorem annularNegativePotentialL2_ae_zero (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : Y =ᵐ[volumeOn (roundAnnulus z a b)] 0) :
    annularNegativePotentialL2 hd z ha hab Y =ᵐ[volumeOn (roundAnnulus z a b)] 0 := by
  let A := roundAnnulus z a b
  have hy : GradMemLpOn A 2 Y := fun i =>
    MemLp.ae_eq (hY.symm.mono fun _ hx => congrArg (fun v : Vec d => v i) hx) MemLp.zero
  have hs : IsWeakSolution (0 : H1Function A) 0 Y := by
    refine ⟨MemLp.zero, hy, fun w => ?_⟩
    have ht : (fun x => vecDot (Y x) (w.grad x)) =ᵐ[volumeOn A] 0 := by
      filter_upwards [hY] with x hx
      simp only [hx, Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero]
    rw [integral_congr_ae ht]
    simp only [H1Function.zero_grad, Pi.zero_apply, vecDot, zero_mul,
      Finset.sum_const_zero, integral_zero, add_zero]
  have h := annularFluxPotential_ae_eq hd z ha hab hy 0 (by
    simp only [MeanZeroOn, H1Function.zero_toFun, Pi.zero_apply, integral_zero]) hs
  rw [annularNegativePotentialL2_eq hd z ha hab hy]
  filter_upwards [h] with x hx
  simp only [hx, H1Function.zero_toFun, Pi.zero_apply, neg_zero]

/-- The scaled (L²) bound for the negative potential. -/
theorem annularNegativePotentialL2_norm (hd : 2 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      ∀ {Y : Vec d → Vec d} (_hY : GradMemLpOn (roundAnnulus z (r * a) (r * b)) 2 Y),
        let A := roundAnnulus z (r * a) (r * b)
        let P := annularNegativePotentialL2 hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) Y
        MemLp P 2 (volumeOn A) ∧
        eLpNorm P 2 (volumeOn A) ≤ ENNReal.ofReal (C * r) * vecLpNorm 2 A Y := by
  obtain ⟨C, hC, he⟩ := annularFluxPotential_l2_bound hd ha hab
  refine ⟨C, hC, ?_⟩
  intro z r hr Y hY
  dsimp only
  rw [annularNegativePotentialL2_eq hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY]
  exact ⟨(annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr)
    hY).memL2.neg, by
      change eLpNorm (-(annularFluxPotential hd z (mul_pos hr ha)
        (mul_lt_mul_of_pos_left hab hr) hY).toFun) 2 _ ≤ _
      rw [eLpNorm_neg]
      exact he z hr hY⟩

/-- The square-integrable field step, with an optional exterior anchor. -/
@[expose] noncomputable def annularFillL2Step (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (ξ : Vec d → ℝ) (anchor : Option (Set (Vec d)))
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  let P := annularNegativePotentialL2 hd z ha hab Y
  fillFieldStep ξ (match anchor with
    | none => P
    | some Z => anchoredFillPotential Z P) Y

private theorem annularNegativePotentialL2_gradient (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {U : Set (Vec d)}
    (hA : roundAnnulus z a b ⊆ U) (w : H1Function U) :
    annularNegativePotentialL2 hd z ha hab w.grad =ᵐ[volumeOn (roundAnnulus z a b)]
      fun x => integralAverage (roundAnnulus z a b) w - w x := by
  have hw : GradMemLpOn (roundAnnulus z a b) 2 w.grad :=
    (w.restrict (isOpen_roundAnnulus z a b) hA).gradMemL2
  rw [annularNegativePotentialL2_eq hd z ha hab hw]
  exact fillNegativePotential_gradient hd z ha hab hA w

/-- The uncut step sends the original gradient to the gradient of the scalar
interpolation with its annular mean. -/
theorem annularFillL2Step_uncut_gradient (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)]
    (hU : IsOpen U) (hA : roundAnnulus z a b ⊆ U) (w : H1Function U)
    {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ)
    (hL : 0 ≤ L) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U)
    (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0) :
    HasWeakGradientOn U (fillScalarStep ξ (integralAverage (roundAnnulus z a b) w) w)
      (annularFillL2Step hd z ha hab ξ none w.grad) :=
  fillScalarStep_weakGradient hU w _ hξ hL hRange hξc hξU (isOpen_roundAnnulus z a b).measurableSet
    hOff (annularNegativePotentialL2_gradient hd z ha hab hA w)

/-- The anchored step sends the gradient to that of interpolation with zero,
provided the input vanishes on the exterior anchor. -/
theorem annularFillL2Step_cut_gradient (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {U Z : Set (Vec d)} [IsFiniteMeasure (volumeOn U)]
    (hU : IsOpen U) (hA : roundAnnulus z a b ⊆ U) (w : H1Function U)
    (hZA : Z ⊆ roundAnnulus z a b) (hZ₀ : 0 < volume Z) (hZt : volume Z ≠ ∞)
    (hw : ∀ᵐ x ∂volumeOn Z, w x = 0)
    {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ)
    (hL : 0 ≤ L) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U)
    (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0) :
    HasWeakGradientOn U (fillScalarStep ξ 0 w)
      (annularFillL2Step hd z ha hab ξ (some Z) w.grad) := by
  have h := anchoredFillPotential_eq_neg hZA hZ₀ hZt
    (annularNegativePotentialL2_gradient hd z ha hab hA w) hw
  exact fillScalarStep_weakGradient hU w _ hξ hL hRange hξc hξU (isOpen_roundAnnulus z a b).measurableSet
    hOff (by simpa only [zero_sub] using h)

end IsotropicDrift.Construction

end
