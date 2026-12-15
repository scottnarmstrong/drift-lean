/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.RawOperators
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Scalar flattening on sampling balls

Part (i) of Lemma l.flattening, Section 8.
-/

public section

open Filter Function MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening

/-- The flattened scalar function has a zero-trace correction supported on
the cutoff supports, is constant on each core, and has an a.e. gradient
bound by the centered maximal function. -/
theorem flattening_i (d : ℕ) (hd : 3 ≤ d) (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
        (A : SamplingFamily d ι Ω C₁) (v : H1Function Ω),
        MemH10 Ω (fun x => A.flat v x - v x) ∧
        (∀ x ∉ ⋃ i, tsupport (A.cutoff i), A.flat v x - v x = 0) ∧
        (∀ i, ∃ a : ℝ, ∀ x ∈ A.core i, A.flat v x = a) ∧
        ∀ᵐ x ∂volumeOn Ω, ENNReal.ofReal (vecEuclideanNorm ((A.flatH1 hΩ v).grad x)) ≤
          ENNReal.ofReal C * SamplingFamily.fieldMaximal Ω v.grad x := by
  obtain ⟨C, hC, h⟩ := SamplingFamily.exists_operator_maximal_bounds d (by omega) C₁
  refine ⟨C, hC, ?_⟩
  intro ι _ Ω hΩ A v
  refine ⟨A.flat_sub_memH10 hΩ v, ?_, A.flat_constant_on_core v, ?_⟩
  · intro x hx
    rw [A.flat_eq_of_cutoffs_eq_zero, sub_self]
    exact fun i => image_eq_zero_of_notMem_tsupport fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  have hm : AEMeasurable v.grad (volumeOn Ω) :=
    AEMeasurable.of_eval fun i => (v.gradMemL2 i).aestronglyMeasurable.aemeasurable
  have hn : MemLp (fun x => vecEuclideanNorm (v.grad x)) 2 (volumeOn Ω) := by
    simpa only [HilbertVec.norm_eq_vecEuclideanNorm, toHilbertVecField, HilbertVec.toVec_toHilbertVec]
      using (gradMemLpOn_iff_memLp_toHilbertVecField.mp v.gradMemL2).norm
  filter_upwards [h hΩ.measurableSet A v.grad hm hn,
    A.gradientOperator_eq_flatH1_grad (by omega) hΩ v] with x hx he
  rw [← he]
  exact hx.1

end IsotropicDrift.Foundations.Flattening
