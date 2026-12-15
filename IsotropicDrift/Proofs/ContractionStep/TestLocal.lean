/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
import IsotropicDrift.Proofs.ContractionStep.Deviation
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import Mathlib.Topology.Instances.Matrix

/-! # Locality of the matrix test given locality of the individual cube matrices (Section 10) -/

public section

open Set MeasureTheory Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isClosed_loewner_le (B : Mat2 d) : IsClosed {A | LoewnerLE A B} := by
  have heq : {A | LoewnerLE A B} = ⋂ v : Vec2 d, {A | v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter, LoewnerLE]
  rw [heq]
  exact isClosed_iInter fun v => isClosed_le
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const

/-- Assemble the locality clause of the contraction test from the
measurability of the unmodified tile matrices. The stop events are recovered
from the actual induction hypothesis. -/
theorem measurableSet_contrTest_of_tile_matrices {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n : ℕ} (hRun : IsRunUpTo p kit P X run n)
    (hInd : InductionHypothesis p kit P X run n) (z : Fin d → ℤ)
    (hgap : contrSide p n + 60 * p.S.r n ≤ p.S.r (n + 1)) :
    let H := contrSide p n
    let T := p.S.r (n + 1)
    let W := cube (latticePoint z) (5 * T)
    let S := contrTiles p n
    let x := fun (y j : Fin d → ℤ) => latticePoint y + H • latticePoint j
    let V := fun y j => cube (x y j) H
    let c := fun y j (ω : RealSpace d p.Lam) =>
      cubeCoeff p.K (holes p (run.state n ω.val).labels) (run.state n ω.val) ω.val
        (run.sigma n) (V y j)
    ∀ (hData : ∀ y : Fin d → ℤ, cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * T) →
      ∀ j ∈ S, ∀ ω, IsCGData (V y j) (c y j ω)),
      (∀ y hy j hj, Measurable[realSigmaOn p.Lam (p.S.m n) W]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (V y j) (c y j ω) (hData y hy j hj ω))) →
      MeasurableSet[realSigmaOn p.Lam (p.S.m n) W]
        {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.val} := by
  classical
  intro H T W S x V c hData hMatrix
  let inst : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) W
  let C (y : Fin d → ℤ) := cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * T)
  let A (y : Fin d → ℤ) (hy : C y) (j : Fin d → ℤ) (ω : RealSpace d p.Lam) :=
    if hj : j ∈ S then
      if IsStopped p run n (good p kit run n) (x y j) ω.val
        then bSigma (run.sigma n)
        else coarseGrainedMatrix (V y j) (c y j ω) (hData y hy j hj ω)
    else 0
  have hA (y : Fin d → ℤ) (hy : C y) (j : Fin d → ℤ) (hj : j ∈ S) :
      Measurable (A y hy j) := by
    simp only [A, dite_eq_left hj]
    have hStop : MeasurableSet {ω : RealSpace d p.Lam |
        IsStopped p run n (good p kit run n) (x y j) ω.val} :=
      realSigmaOn_mono_region (contr_tile_window_subset_test_window p n z y hy hgap j hj) _
        (measurableSet_isStopped_of_induction hRun hInd (x y j))
    exact Measurable.ite hStop measurable_const (hMatrix y hy j hj)
  let B : Mat2 d := (1 + p.S.eps (n + 1) / 40) • bSigma (run.sigma (n + 1))
  let F (i : {y : Fin d → ℤ // C y}) (ω : RealSpace d p.Lam) :=
    (H / T) ^ d • ∑ j ∈ S, A i.val i.property j ω
  have hF (i : {y : Fin d → ℤ // C y}) : Measurable (F i) := by
    apply measurable_pi_iff.mpr
    intro k
    apply measurable_pi_iff.mpr
    intro l
    simp only [F, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    apply Measurable.const_mul
    exact Finset.measurable_sum S fun j hj => (hA i.val i.property j hj).eval_matrix
  have heq : {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.val} =
      ⋂ i : {y : Fin d → ℤ // C y}, (F i) ⁻¹' {A | LoewnerLE A B} := by
    ext ω
    rw [Set.mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      obtain ⟨A', hA', htest⟩ := h i.val i.property
      change LoewnerLE (F i ω) B
      have hsum : (∑ j ∈ S, A i.val i.property j ω) = ∑ j ∈ S, A' j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [A, dite_eq_left hj]
        by_cases hs : IsStopped p run n (good p kit run n) (x i.val j) ω.val
        · rw [ite_eq_left hs, (hA' j hj).1 hs]
        · rw [ite_eq_right hs]
          exact ((coarseGrainedMatrix_spec (hData i.val i.property j hj ω)).2 _
            ((hA' j hj).2 hs).2).symm
      simpa only [F, hsum] using htest
    · intro h y hy
      refine ⟨fun j => A y hy j ω, ?_, h ⟨y, hy⟩⟩
      intro j hj
      have hj' : j ∈ S := hj
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · change IsStopped p run n (good p kit run n) (x y j) ω.val at hs
        simp only [A, dite_eq_left hj', ite_eq_left hs]
      · change ¬ IsStopped p run n (good p kit run n) (x y j) ω.val at hs
        simp only [A, dite_eq_left hj', ite_eq_right hs]
        exact ⟨hData y hy j hj' ω, (coarseGrainedMatrix_spec (hData y hy j hj' ω)).1⟩
  rw [heq]
  exact MeasurableSet.iInter fun i => (isClosed_loewner_le B).measurableSet.preimage (hF i)

end IsotropicDrift.Construction
