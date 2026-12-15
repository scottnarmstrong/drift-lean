/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.OrthantProjection

/-!
# Compatible Lebesgue-space projections on the orthant shell

Section 4 of an earlier version, proof step `e.annular.8`.
The higher-exponent gradient projection has the same underlying field
as the energy projection.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

/-- The closed energy gradient subspace. -/
noncomputable def energyGradientClosure (U : Set (Vec d)) : Submodule ℝ (HilbertVectorLp U 2) :=
  (LinearMap.range (h1GradientCLM (U := U)).toLinearMap).topologicalClosure

private instance (U : Set (Vec d)) : CompleteSpace (energyGradientClosure U) :=
  (LinearMap.range (h1GradientCLM (U := U)).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- The orthogonal projection onto the closed energy gradients. -/
noncomputable def energyProjection (U : Set (Vec d)) :
    HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2 :=
  (energyGradientClosure U).starProjection

/-- Energy projection is a contraction on square-integrable fields. -/
theorem norm_energyProjection_le (U : Set (Vec d)) : ‖energyProjection U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => ?_
  rw [one_mul]
  exact (energyGradientClosure U).norm_starProjection_apply_le _

/-- Every all-test flux solution has the energy-projected gradient. -/
theorem energyProjection_eq_gradient {U : Set (Vec d)} {u : H1Function U} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) :
    energyProjection U hu.2.1.toHilbertVectorLp = u.gradMemL2.toHilbertVectorLp := by
  have he : u.gradMemL2.toHilbertVectorLp = h1GradientCLM u.toW1pFunction.toW1pGraph := by
    apply MeasureTheory.Lp.ext
    exact u.gradMemL2.coeFn_toHilbertVectorLp.trans u.toW1pFunction.coeFn_toW1pGraph_snd.symm
  rw [he]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact subset_closure (LinearMap.mem_range_self _ _)
  · intro y hy
    let g := h1GradientCLM u.toW1pFunction.toW1pGraph
    let q := hu.2.1.toHilbertVectorLp
    have hSet : IsClosed {z : HilbertVectorLp U 2 | inner ℝ (q - g) z = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    apply closure_minimal ?_ hSet hy
    rintro z ⟨v, rfl⟩
    rw [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
    let w := v.toH1Function
    have h := hu.2.2 w
    have hz : (∫ x in U, (0 : Vec d → ℝ) x * w x) = 0 := by
      simp only [Pi.zero_apply, zero_mul, integral_zero]
    rw [hz, zero_add] at h
    rw [u.setIntegral_vecDot_grad_eq_inner,
      setIntegral_vecDot_eq_inner_of_ae_eq q (h1GradientCLM w.toW1pFunction.toW1pGraph)
        F w.grad hu.2.1.coeFn_toHilbertVectorLp w.toW1pFunction.coeFn_toW1pGraph_snd,
      H1Graph.toW1pGraph_toH1Function] at h
    exact h.symm

/-- Lebesgue inclusion of a higher-exponent native field keeps its
underlying energy class. -/
theorem lpInclusion_eq_native_field {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) {F : Vec d → Vec d}
    (hF : GradMemLpOn U (ENNReal.ofReal p) F) (hF₂ : GradMemLpOn U 2 F) :
    lpInclusion hp hF.toHilbertVectorLp = hF₂.toHilbertVectorLp := by
  apply MeasureTheory.Lp.ext
  rw [lpInclusion_coeFn]
  exact hF.coeFn_toHilbertVectorLp.trans hF₂.coeFn_toHilbertVectorLp.symm

/-- Each straightened crescent has finite volume. -/
instance orthantShell_isFiniteMeasure (I : Finset (Fin d)) :
    IsFiniteMeasure (volumeOn (orthantShell I 2)) :=
  isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono inter_subset_left)
      (volume_roundAnnulus_lt_top (0 : Vec d) 1 (by norm_num : (0 : ℝ) ≤ 2))).ne

private theorem exists_orthantFluxSolution (hd : 2 ≤ d) (I : Finset (Fin d))
    {F : Vec d → Vec d} (hF : GradMemLpOn (orthantShell I 2) 2 F) :
    ∃ u : H1Function (orthantShell I 2), IsWeakSolution u 0 F := by
  let U := orthantShell I 2
  have hpos : 0 < volume U := (isOpen_orthantShell I 2).measure_pos _
    (orthantShell_nonempty (by omega) I (by norm_num))
  have hfin : volume U < ∞ := (measure_mono inter_subset_left).trans_lt
    (volume_roundAnnulus_lt_top (0 : Vec d) 1 (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨C, hC, hP⟩ := exists_poincare_sq_on_orthantShell hd (show (1 : ℝ) < 2 by norm_num)
  have hc := hP I
  rw [← Real.sq_sqrt hC] at hc
  have hz : MeanZeroOn U (0 : Vec d → ℝ) := by simp only [MeanZeroOn, Pi.zero_apply, integral_zero]
  obtain ⟨u, _, hu, _⟩ := exists_weakSolution_of_poincare hpos hfin (Real.sqrt_nonneg C)
    hc MemLp.zero hz hF
  exact ⟨u, hu⟩

/-- The energy projection has a bounded realization at each finite
exponent at least two on the straightened shell. The bound is uniform
over all choices of the parent rows. -/
theorem exists_orthantProjection (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Finset (Fin d)),
      let U := orthantShell I 2
      ∃ P : HilbertVectorLp U (ENNReal.ofReal p) →L[ℝ] HilbertVectorLp U (ENNReal.ofReal p),
        ‖P‖ ≤ C ∧ (lpInclusion hp).comp P = (energyProjection U).comp (lpInclusion hp) := by
  obtain ⟨C, hC, hproj⟩ := exists_gradient_projection_bound_on_orthantShell hd hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun I => ?_⟩
  let U := orthantShell I 2
  let J : HilbertVectorLp U (ENNReal.ofReal p) →L[ℝ] HilbertVectorLp U 2 := lpInclusion hp
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hrepr (F : HilbertVectorLp U (ENNReal.ofReal p)) :
      ∃ V : HilbertVectorLp U (ENNReal.ofReal p), J V = energyProjection U (J F) ∧
        ‖V‖ ≤ C.toReal * ‖F‖ := by
    let f : Vec d → Vec d := fun x => (F x).toVec
    have hf : GradMemLpOn U (ENNReal.ofReal p) f := by
      apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
      have he : toHilbertVecField f = ⇑F := funext fun x => Vec.toHilbertVec_toVec (F x)
      rw [he]
      exact MeasureTheory.Lp.memLp F
    have hf' : GradMemLpOn U 2 f := fun i => (hf i).mono_exponent hp₂
    have hF : hf.toHilbertVectorLp = F := by
      apply MeasureTheory.Lp.ext
      exact hf.coeFn_toHilbertVectorLp.trans
        (Filter.Eventually.of_forall fun x => Vec.toHilbertVec_toVec (F x))
    obtain ⟨u, hu⟩ := exists_orthantFluxSolution hd I hf'
    obtain ⟨hG, hbound⟩ := hproj I u hu hf
    refine ⟨hG.toHilbertVectorLp, ?_, ?_⟩
    · have he : J F = hu.2.1.toHilbertVectorLp := by
        rw [← hF]
        exact lpInclusion_eq_native_field hp hf hf'
      rw [he, energyProjection_eq_gradient hu]
      exact lpInclusion_eq_native_field hp hG u.gradMemL2
    · rw [← hF, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
        GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne hf.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne) hbound
  obtain ⟨P, hP⟩ := exists_bounded_lift J (lpInclusion_injective hp) ((energyProjection U).comp J)
    (fun x => by
      obtain ⟨v, hv, _⟩ := hrepr x
      exact ⟨v, hv⟩)
  refine ⟨P, ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (fun x => ?_),
    ContinuousLinearMap.ext hP⟩
  obtain ⟨v, hv, hnorm⟩ := hrepr x
  have he : P x = v := lpInclusion_injective hp ((hP x).trans hv.symm)
  rw [he]
  exact hnorm

end IsotropicDrift.Foundations.Clearing
