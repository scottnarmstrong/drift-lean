/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularAdjointStep
public import IsotropicDrift.Proofs.Fill.AnnularL2Step
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Pairing for a local adjoint fill

The two Neumann weak equations transpose the annular potential
term. Extending the correction by zero gives the pairing on any
ambient domain that contains the sampling annulus.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra PDE.DGNM
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- The explicit local adjoint formula pairs against the forward
unanchored step on square-integrable fields. -/
theorem fillAnnularAdjointStep_pair (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (hAU : roundAnnulus z (r * a) (r * b) ⊆ U)
    {ξ : Vec d → ℝ} (hξ : Measurable ξ) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    {K : ℝ} (hGrad : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ K)
    (hOff : ∀ x ∉ roundAnnulus z (r * a) (r * b), classicalGradient ξ x = 0)
    {Y Z : Vec d → Vec d} (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z) :
    let A := roundAnnulus z (r * a) (r * b)
    let L := annularFillL2Step hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) ξ none
    (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (fillAnnularAdjointStep A ξ Z x) := by
  intro A L
  let g := fillAdjointSource ξ Z
  let f := fun x => g x - integralAverage A g
  have hA₀ : 0 < volume A := (isOpen_roundAnnulus ..).measure_pos volume
    (roundAnnulus_nonempty (by omega) z (mul_nonneg hr.le ha.le) (mul_lt_mul_of_pos_left hab hr))
  have hAtop := ne_top_of_le_ne_top hU (measure_mono hAU)
  let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hAtop
  have hZA : VecMemLp 2 A Z := fun i => (hZ i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hYA : VecMemLp 2 A Y := fun i => (hY i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hg : MemLp g 2 (volumeOn A) := (fillAdjointSource_lp hGrad hZA).1
  have hgI := hg.integrable (by norm_num)
  have hf : MemLp f 2 (volumeOn A) := hg.sub (memLp_const _)
  have hEx := exists_annularAdjointPotential hd ha hab z hr hf
    (meanZeroOn_sub_integralAverage hgI hA₀ hAtop.lt_top)
  let v := hEx.choose
  let u := annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hYA
  have hu := annularFluxPotential_spec hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hYA
  have hInner := annularAdjointPotential_pair hAtop hu.2 hu.1 hEx.choose_spec hg rfl
  let D := fun x => vecDot ((1 - ξ x) • Y x) (Z x)
  let R := fun x => g x * u x
  let S := fun x => vecDot (Y x) (v.grad x)
  have hl : (fun x => vecDot (L Y x) (Z x)) = fun x => D x - A.indicator R x := by
    funext x
    have hP : annularNegativePotentialL2 hd z (mul_pos hr ha)
        (mul_lt_mul_of_pos_left hab hr) Y = fun y => -u y := by
      rw [annularNegativePotentialL2, dite_eq_left
        (show GradMemLpOn (roundAnnulus z (r * a) (r * b)) 2 Y from hYA)]
    change vecDot (fillFieldStep ξ (annularNegativePotentialL2 hd z _ _ Y) Y x) (Z x) = _
    rw [hP]
    simp only [fillFieldStep, vecDot_add_left, vecDot_smul_left, neg_mul, ← sub_eq_add_neg]
    rw [show (1 - ξ x) * vecDot (Y x) (Z x) = D x from (vecDot_smul_left _ _ _).symm]
    change D x - u x * g x = D x - A.indicator R x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      change _ = D x - g x * u x
      rw [mul_comm (u x)]
    · rw [indicator_of_notMem hx]
      have hzero : g x = 0 := by
        change vecDot (classicalGradient ξ x) (Z x) = 0
        rw [hOff x hx, vecDot_zero_left]
      rw [hzero, mul_zero, sub_zero]
  have hr' : (fun x => vecDot (Y x) (fillAnnularAdjointStep A ξ Z x)) = fun x => D x - A.indicator S x := by
    funext x
    change vecDot (Y x) ((1 - ξ x) • Z x - A.indicator (fillScalarNeumannGrad A f) x) = _
    rw [fillScalarNeumannGrad_eq hEx, sub_eq_add_neg, vecDot_add_right, vecDot_smul_right,
      ← neg_one_smul ℝ, vecDot_smul_right, neg_one_mul, ← sub_eq_add_neg]
    rw [show (1 - ξ x) * vecDot (Y x) (Z x) = D x from (vecDot_smul_left _ _ _).symm]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecDot_zero_right]
  have hDA : IntegrableOn D U := by
    apply integrableOn_vecDot_of_memVectorL2On _ hZ
    intro i
    have hM : MemLp (fun x => 1 - ξ x) ⊤ (volumeOn U) := by
      apply memLp_top_of_bound (measurable_const.sub hξ).aestronglyMeasurable 1
      exact Eventually.of_forall fun x => by
        change ‖1 - ξ x‖ ≤ 1
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hRange x).2)]
        exact sub_le_self _ (hRange x).1
    exact hM.mul (hY i)
  have hA : MeasurableSet A := (isOpen_roundAnnulus ..).measurableSet
  have hRestrict : (volumeOn U).restrict A = volumeOn A :=
    Measure.restrict_restrict_of_subset hAU
  have hR : Integrable R ((volumeOn U).restrict A) := by
    rw [hRestrict]
    exact integrableOn_mul_of_memL2On hg u.memL2
  have hS : Integrable S ((volumeOn U).restrict A) := by
    rw [hRestrict]
    exact integrableOn_vecDot_of_memVectorL2On hYA v.gradMemL2
  rw [hl, hr', integral_sub hDA ((integrable_indicator_iff hA).mpr hR),
    integral_sub hDA ((integrable_indicator_iff hA).mpr hS),
    integral_indicator hA, integral_indicator hA, hRestrict]
  exact congrArg (fun t => (∫ x in U, D x) - t) hInner

end IsotropicDrift.Construction

end
