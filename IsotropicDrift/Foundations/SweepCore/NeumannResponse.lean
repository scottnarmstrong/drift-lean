/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
import IsotropicDrift.Foundations.Neumann.FluxAffine
import PDEFoundation.PDE.DGNM.ScalingMeasure

/-!
# A fixed Neumann response for the sweep

The scalar Neumann solve in Section 8 is obtained from
the continuous linear unit-ball response by translation and dilation.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.SweepCore

open PDE Neumann

variable {d : ℕ}

private theorem unitResponse_exists (d : ℕ) :
    let U := euclideanBall (0 : Vec d) 1
    ∃ P : ScalarLp U 2 →L[ℝ] HilbertVectorLp U 2,
      ∀ {u : H1Function U} {g : Vec d → ℝ} (hu : IsWeakSolution u g 0),
        P (hu.1.toLp g) = u.gradMemL2.toHilbertVectorLp := by
  intro U
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_volumeOn_euclideanBall 0 zero_le_one
  have hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have hP := centeredPoincare_sq_on_boundedConvexDomain hU
    (hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos)
    (by positivity) ⟨0, center_mem_euclideanBall 0 one_pos⟩
  exact exists_scalarGradientResponse (volume_euclideanBall_pos _ one_pos) hU.volume_lt_top
    (by positivity) hP

/-- The single continuous linear operator used by ball Neumann solves in
dimension `d`. -/
noncomputable def sweepUnitResponse (d : ℕ) :
    ScalarLp (euclideanBall (0 : Vec d) 1) 2 →L[ℝ]
      HilbertVectorLp (euclideanBall (0 : Vec d) 1) 2 :=
  Classical.choose (unitResponse_exists d)

/-- The fixed response agrees with the gradient of any Neumann solution
on the unit ball. -/
theorem sweepUnitResponse_eq_grad {u : H1Function (euclideanBall (0 : Vec d) 1)}
    {g : Vec d → ℝ} (hu : IsWeakSolution u g 0) :
    sweepUnitResponse d (hu.1.toLp g) = u.gradMemL2.toHilbertVectorLp :=
  Classical.choose_spec (unitResponse_exists d) hu

/-- Pull a scalar datum on a positive-radius ball to the unit ball, with
the scale appropriate for recovering the original solution gradient. -/
theorem memLp_sweepPullback {c : Vec d} {R : ℝ} (hR : 0 < R)
    {g : Vec d → ℝ} (hg : MemLp g 2 (volumeOn (euclideanBall c R))) :
    MemLp (fun x => R * g (R • x + c)) 2 (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  have hm : Measure.map (fun x : Vec d => R • x + c) (volumeOn (euclideanBall (0 : Vec d) 1)) =
      ENNReal.ofReal ((R ^ d)⁻¹) • volumeOn (euclideanBall c R) := by
    rw [DGNM.map_affineScale_volumeOn c hR, ← euclideanBall_eq_translateSet_smul_unit_of_pos c hR]
  have hmap : MemLp g 2 (Measure.map (fun x : Vec d => R • x + c)
      (volumeOn (euclideanBall (0 : Vec d) 1))) := by
    rw [hm]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (hmap.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable).const_mul R

/-- The gradient of a solution on a physical ball, pulled back as an
`L²` class, is the fixed response to the rescaled scalar datum. -/
theorem sweepUnitResponse_eq_pullback {c : Vec d} {R : ℝ} (hR : 0 < R)
    {u : H1Function (euclideanBall c R)} {g : Vec d → ℝ} (hu : IsWeakSolution u g 0) :
    ⇑(sweepUnitResponse d ((memLp_sweepPullback hR hu.1).toLp (fun x => R * g (R • x + c)))) =ᵐ[
      volumeOn (euclideanBall (0 : Vec d) 1)] fun x => toHilbertVecField u.grad (R • x + c) := by
  have hU := euclideanBall_eq_translateSet_smul_unit_of_pos c hR
  have cast_solution {U V : Set (Vec d)} (h : U = V) {w : H1Function U}
      (hw : IsWeakSolution w g 0) :
      ∃ w' : H1Function V, IsWeakSolution w' g 0 ∧ w'.grad = w.grad := by
    subst V
    exact ⟨w, hw, rfl⟩
  obtain ⟨u₀, hu₀, hu₀g⟩ := cast_solution hU hu
  obtain ⟨v, hv, hs⟩ := hu₀.pullback_affine c hR
  have hz : (fun x : Vec d => (0 : Vec d → Vec d) (R • x + c)) = 0 := rfl
  rw [hz] at hs
  rw [sweepUnitResponse_eq_grad hs]
  refine v.gradMemL2.coeFn_toHilbertVectorLp.trans (Filter.EventuallyEq.of_eq ?_)
  rw [hv, hu₀g]
  rfl

/-- The zero-extended Neumann response on a physical ball. The unit-ball
operator acts on the scaled source and the resulting vector is transported
back without an amplitude factor. -/
@[expose] noncomputable def sweepNeumannResponse (c : Vec d) (R : ℝ) (g : Vec d → ℝ) :
    Vec d → Vec d := by
  classical
  let f := fun x => R * g (R • x + c)
  exact if 0 < R then
    if hf : MemLp f 2 (volumeOn (euclideanBall (0 : Vec d) 1)) then
      (euclideanBall c R).indicator (fun x =>
        (sweepUnitResponse d (hf.toLp f) (R⁻¹ • (x - c))).toVec)
    else 0
  else 0

/-- The physical response has the same ambient a.e. class as the
zero extension of the gradient of any weak solution. -/
theorem sweepNeumannResponse_eq_grad {c : Vec d} {R : ℝ} (hR : 0 < R)
    {u : H1Function (euclideanBall c R)} {g : Vec d → ℝ} (hu : IsWeakSolution u g 0) :
    sweepNeumannResponse c R g =ᵐ[volume] (euclideanBall c R).indicator u.grad := by
  let U := euclideanBall c R
  let B := euclideanBall (0 : Vec d) 1
  let f := fun x => R * g (R • x + c)
  have hf : MemLp f 2 (volumeOn B) := memLp_sweepPullback hR hu.1
  let P := sweepUnitResponse d (hf.toLp f)
  have hb : (fun x => (P (R⁻¹ • (R • x + c - c))).toVec) =ᵐ[volumeOn B]
      (fun x => u.grad (R • x + c)) := by
    filter_upwards [sweepUnitResponse_eq_pullback hR hu] with x hx
    have hAx : R⁻¹ • (R • x + c - c) = x := by
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [hAx]
    exact congrArg (fun v : HilbertVec d => v.toVec) hx
  have hc := (DGNM.ae_comp_affineScale_iff (V := B) c hR
    (P := fun x => (P (R⁻¹ • (x - c))).toVec = u.grad x)).mp hb
  rw [← euclideanBall_eq_translateSet_smul_unit_of_pos c hR] at hc
  classical
  unfold sweepNeumannResponse
  rw [ite_eq_left hR, dite_eq_left hf]
  change U.indicator (fun x => (P (R⁻¹ • (x - c))).toVec) =ᵐ[volume] U.indicator u.grad
  have hUm := measurableSet_euclideanBall c R
  filter_upwards [(ae_restrict_iff' hUm).mp hc] with x hx
  by_cases hxU : x ∈ U
  · simp only [indicator_of_mem hxU]
    exact hx hxU
  · simp only [indicator_of_notMem hxU]

/-- For each source, the physical response is a measurable vector
representative. -/
theorem measurable_sweepNeumannResponse (c : Vec d) (R : ℝ) (g : Vec d → ℝ) :
    Measurable (sweepNeumannResponse c R g) := by
  classical
  unfold sweepNeumannResponse
  split
  · dsimp only
    split
    · rename_i hg
      let P := sweepUnitResponse d (hg.toLp (fun x => R * g (R • x + c)))
      have hscale : Measurable (fun x : Vec d => R⁻¹ • (x - c)) := by fun_prop
      have hP : Measurable (fun x : Vec d => P x) := (Lp.stronglyMeasurable P).measurable
      apply Measurable.indicator _ (measurableSet_euclideanBall c R)
      apply Measurable.of_eval
      intro i
      have hi : Continuous (fun v : HilbertVec d => v.toVec i) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous)
      exact hi.measurable.comp (hP.comp hscale)
    · exact measurable_const
  · exact measurable_const

end IsotropicDrift.Foundations.SweepCore
