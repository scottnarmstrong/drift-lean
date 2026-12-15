/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import PDEFoundation.Sobolev.W1p.Mean

/-! # Deterministic clauses of the stage-zero induction -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Ω → Realization d} {run : Run d}

private theorem initial_admissible :
    IsAdmissibleHierarchy p.S 0 (State.initial : State d).labels ∧
      LabelCountFive p.S (State.initial : State d).labels := by
  simp [State.initial, IsAdmissibleHierarchy, IsHierarchy, LabelCountFive]

/-- At stage zero the hierarchy is empty (Section 10). -/
theorem stage_zero_geometry (h : IsRunUpTo p kit P X run 0) (ω : Realization d) :
    IsAdmissibleHierarchy p.S 0 (run.state 0 ω).labels ∧
      LabelCountFive p.S (run.state 0 ω).labels := by
  rw [h.state_zero]
  exact initial_admissible

private theorem w1pLoc_const (c : ℝ) :
    PDE.W1pLoc (univ : Set (PDE.Vec d)) (2 * d : ℕ) (fun _ => c) := by
  intro V _ hV _
  have : IsFiniteMeasure (PDE.volumeOn V) :=
    ⟨by
      rw [PDE.volumeOn, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hV.measure_lt_top⟩
  exact ⟨PDE.W1pFunction.const c, .of_forall fun _ => rfl⟩

/-- The initial density and gauge satisfy the field bounds of H3 (Section 10). -/
theorem stage_zero_fields (h : IsRunUpTo p kit P X run 0) (ω : Realization d) :
    IsW1pLocWithGrad (2 * d : ℕ) (run.state 0 ω).fields.rho (run.state 0 ω).fields.drho ∧
    (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state 0 ω).fields.h x i j)
      ((run.state 0 ω).fields.dh i j)) ∧
    (∀ x, 0 < (run.state 0 ω).fields.rho x) ∧
    (∀ x, ((run.state 0 ω).fields.h x).transpose = -(run.state 0 ω).fields.h x) ∧
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ removedSet p 0 (run.state 0 ω).labels →
      ∀ ξ : PDE.Vec d,
        PDE.vecEuclideanNorm (PDE.matVecMul ((run.state 0 ω).fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-(((0 : ℕ) : ℝ) + 1))) - |(run.state 0 ω).fields.rho x - 1|) *
            PDE.vecEuclideanNorm ξ := by
  have hr := h.state_representative 0 le_rfl ω
  rw [h.state_zero] at hr ⊢
  refine ⟨⟨w1pLoc_const 1, hr.2.2.1, fun K hK => (hr.2.2.2.2 K hK.isBounded).1⟩,
    fun i j => ⟨w1pLoc_const 0, hr.2.2.2.1 i j, fun K hK =>
      (hr.2.2.2.2 K hK.isBounded).2 i j⟩, fun _ => zero_lt_one, ?_, ?_⟩
  · intro x
    change (0 : PDE.Mat d).transpose = -0
    rw [Matrix.transpose_zero, neg_zero]
  · refine .of_forall fun x _ ξ => ?_
    change PDE.vecEuclideanNorm (PDE.matVecMul 0 ξ) ≤
      (p.K.cEff / 2 * (1 - (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) + 1))) - |(1 : ℝ) - 1|) *
        PDE.vecEuclideanNorm ξ
    have hz : PDE.matVecMul (0 : PDE.Mat d) ξ = 0 := by
      ext i
      simp [PDE.matVecMul]
    rw [hz, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    have hpow : (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) + 1)) = 2⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [hpow, sub_self, abs_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg p.K.cEff_pos.le (by norm_num)) (by norm_num))
      (PDE.vecEuclideanNorm_nonneg ξ)

private theorem holes_empty : holes p (∅ : Set (Label d)) = ∅ := by
  have hempty (n k : ℕ) : insertionSteps 2.50 (∅ : Set (LBall d)) n k = ∅ := by
    induction k with
    | zero => rfl
    | succ k ih => simp [insertionSteps, ih]
  simp [holes, holeSet, rootedComponents, obstacleBalls, retained, holeList,
    insertionFrom, hempty, IsRootIn]

private theorem initial_cubeCoeff (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) :
    cubeCoeff p.K (holes p ∅) State.initial ω σ Q = ω.a := by
  funext x
  simp [cubeCoeff, State.initial, pendingMaterial, faceModified, State.coeff, FieldPair.one, gaugedCoeff]

private theorem initial_residual (ω : Realization d) (m : ℕ) :
    State.residual State.initial ω m = ω.b m := by
  funext x i
  simp [State.residual, State.initial, FieldPair.one, gaugedDrift, PDE.matVecMul]

/-- The defining stage-zero event implies the three good-event bounds (Section 10). -/
theorem stage_zero_good_bounds (h : IsRunUpTo p kit P X run 0) (ω : Realization d)
    (z : Fin d → ℤ) (hg : good p kit run 0 z ω) :
    GoodEventBounds p (holes p (run.state 0 ω).labels) 0 (run.sigma 0) (run.state 0 ω) ω z := by
  rw [good_zero] at hg
  rw [h.state_zero]
  change GoodEventBounds p (holes p ∅) 0 (run.sigma 0) State.initial ω z
  unfold GoodEventBounds
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [holes_empty (p := p)]
    simp
  · intro k hk y hy _
    rw [initial_cubeCoeff]
    exact hg.1 k hk y hy
  · intro x hx
    rw [initial_residual]
    have hmat : pendingMaterial (holes p ∅) (State.initial : State d).pending = ∅ := by
      simp [State.initial, pendingMaterial]
    rw [hmat, compl_empty, indicator_univ]
    refine (hg.2 x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_self
    · exact mul_nonneg (by unfold ScaleParameters.eps ScaleParameters.r; positivity) (Real.rpow_nonneg (by
        unfold ScaleParameters.bigL ScaleParameters.r
        positivity) _)
    · norm_num

/-- The density moment at stage zero is bounded by the H6 threshold (Section 10). -/
theorem stage_zero_moments [IsProbabilityMeasure P] (h : IsRunUpTo p kit P X run 0)
    (z : Fin d → ℤ) :
    densityMomentAt P (fun ω => (run.state 0 (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
      ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) := by
  unfold densityMomentAt
  simp only [h.state_zero, State.initial, FieldPair.one, one_pow, inv_one, ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) + 1 ∂P :=
      lintegral_mono fun _ => add_le_add (iSup_le fun _ => iSup_le fun _ => le_rfl)
        (iSup_le fun _ => iSup_le fun _ => le_rfl)
    _ = ENNReal.ofReal 2 := by norm_num [lintegral_const, measure_univ]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
      (2 : ℝ) ≤ 4 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num))

end IsotropicDrift.Construction

end
