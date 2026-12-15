/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.EnergyDensity
public import IsotropicDrift.Foundations.Neumann.Energy
import IsotropicDrift.Proofs.Clearing.MeasurableL2
import IsotropicDrift.Proofs.Clearing.MeasurableMoments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.Trace.Smooth.PullbackBound

/-! # Joint measurability of the physical Neumann gradients -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Construction

private theorem gradient_moment_eq_source {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) (f : Vec d → ℝ) (hu : Neumann.IsWeakSolution u f 0)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (F : Lp ℝ 2 (volume : Measure (Vec d))) (hF : f =ᵐ[volume] ⇑F)
    (hLp : MemLp (U.indicator φ) 2 volume) :
    ⟪indicatedEnergyGradient hU.measurableSet u, indicatedSmoothGradient hU.measurableSet φ hφ hc⟫_ℝ =
      ⟪F, hLp.toLp (U.indicator φ)⟫_ℝ := by
  let v := W1pFunction.ofContDiff hU (hφ.of_le (by norm_num)) hc 2
  let w : H1Function U := ⟨v.toFun, v.grad, v.memLp, v.gradMemLp, v.hasWeakGradient⟩
  have he := hu.2.2 w
  simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at he
  change (∫ x in U, vecDot (u.grad x) (classicalGradient φ x)) = ∫ x in U, f x * φ x at he
  have hleft :
      (∫ x, ⟪indicatedEnergyGradient hU.measurableSet u x,
        indicatedSmoothGradient hU.measurableSet φ hφ hc x⟫_ℝ) =
      (∫ x in U, vecDot (u.grad x) (classicalGradient φ x)) := by
    rw [← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    filter_upwards [indicatedEnergyGradient_ae hU.measurableSet u,
      indicatedSmoothGradient_ae hU.measurableSet φ hφ hc] with y hy hy'
    rw [hy, hy']
    by_cases h : y ∈ U <;> simp only [h, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
      inner_zero_left, toHilbertVecField_apply, inner_toHilbertVec_eq_vecDot]
  have hright :
      (∫ x, ⟪F x, hLp.toLp (U.indicator φ) x⟫_ℝ) = ∫ x in U, f x * φ x := by
    rw [← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    filter_upwards [hF, hLp.coeFn_toLp] with y hy hy'
    rw [← hy, hy']
    by_cases h : y ∈ U <;> simp [h, RCLike.inner_apply, mul_comm]
  rw [L2.inner_def, L2.inner_def, hleft, hright, he]

/-- On bounded open domains with smooth energy-test density, the
zero-extended Neumann gradient is Borel in the domain and the source.
The moments use only the weak equation on the physical domain. -/
theorem measurable_clearing_neumann_gradient {X : Type*} [MeasurableSpace X] {d : ℕ} (hd : 0 < d)
    (U : X → Set (Vec d)) (hU : ∀ a, IsOpen (U a))
    (hUb : ∀ a, Bornology.IsBounded (U a))
    (hin : ∀ a, Extension.HasLocalInwardDirections (U a))
    (hUmeas : MeasurableSet {z : X × Vec d | z.2 ∈ U z.1})
    (F : X → Lp ℝ 2 (volume : Measure (Vec d)))
    (hF : Measurable[inferInstance, borel (Lp ℝ 2 (volume : Measure (Vec d)))] F)
    (f : X → Vec d → ℝ) (hf : ∀ a, f a =ᵐ[volume] ⇑(F a))
    (u : ∀ a, H1Function (U a)) (hu : ∀ a, Neumann.IsWeakSolution (u a) (f a) 0) :
    Measurable[inferInstance, borel (Lp (HilbertVec d) 2 (volume : Measure (Vec d)))]
      (fun a => indicatedEnergyGradient (hU a).measurableSet (u a)) := by
  obtain ⟨φ, hφ, hc, hDense⟩ := exists_clearing_dense_energy_tests d hd
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let HS := Lp ℝ 2 (volume : Measure (Vec d))
  let HV := Lp (HilbertVec d) 2 (volume : Measure (Vec d))
  let : MeasurableSpace HS := borel HS
  let : BorelSpace HS := ⟨rfl⟩
  let : MeasurableSpace HV := borel HV
  let : BorelSpace HV := ⟨rfl⟩
  let G (a : X) : HV := indicatedEnergyGradient (hU a).measurableSet (u a)
  let V (i : ℕ) (a : X) : HV := indicatedSmoothGradient (hU a).measurableSet (φ i) (hφ i) (hc i)
  change Measurable G
  have hIndic {H : Type} [Zero H] [MeasurableSpace H] (v : Vec d → H)
      (hm : Measurable v) : Measurable fun z : X × Vec d => (U z.1).indicator v z.2 := by
    exact (hm.comp measurable_snd).indicator hUmeas
  have hVm (i : ℕ) : Measurable (V i) := by
    have hcG : Continuous (toHilbertVecField (classicalGradient (φ i))) := by
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ)).comp
        (continuous_pi fun j => TraceLane.continuous_classicalGradient_apply (hφ i) j)
    have hFm := hIndic (toHilbertVecField (classicalGradient (φ i))) hcG.measurable
    have hLp (a : X) : MemLp ((U a).indicator (toHilbertVecField (classicalGradient (φ i)))) 2 volume :=
      (memLp_clearing_smooth_gradient (φ i) (hφ i) (hc i)).indicator ((hU a).measurableSet)
    exact measurable_L2_of_joint volume hFm hLp
  apply measurable_of_dense_moving_moments (v := V) hVm _ (fun a => hDense _ (hU a) (hUb a) (hin a) (u a))
  intro i
  change Measurable fun a => ⟪G a, V i a⟫_ℝ
  have hscalarLp (a : X) : MemLp ((U a).indicator (φ i)) 2 volume :=
    ((hφ i).continuous.memLp_of_hasCompactSupport (μ := volume) (hc i)).indicator (hU a).measurableSet
  let test (a : X) : HS := (hscalarLp a).toLp _
  have ht : Measurable test := measurable_L2_of_joint volume
    (hIndic (φ i) (hφ i).continuous.measurable) hscalarLp
  have hm : Measurable fun a => ⟪F a, test a⟫_ℝ := hF.inner ht
  have he (a : X) : ⟪G a, V i a⟫_ℝ = ⟪F a, test a⟫_ℝ :=
    gradient_moment_eq_source (hU a) (u a) (f a) (hu a) (φ i) (hφ i) (hc i) (F a) (hf a) (hscalarLp a)
  simpa only [he] using hm

end IsotropicDrift.Construction
