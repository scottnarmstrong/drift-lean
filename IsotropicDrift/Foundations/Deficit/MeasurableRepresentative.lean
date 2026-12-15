/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.EnergyGap
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Frozen.Defs.IsCGData
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.MinimizerRepresentative
import IsotropicDrift.Foundations.CoarseGrainedMore.BlockMeasurable
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # The weighted adjoint field of the measurable minimizing representative -/

public section

open MeasureTheory Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

private theorem measurable_mulVec_of_measurable {α : Type*} [MeasurableSpace α]
    {m : α → PDE.Mat d} {u : α → PDE.Vec d} (hm : Measurable m) (hu : Measurable u) :
    Measurable (fun x => m x *ᵥ u x) := by
  refine Measurable.of_eval fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (hm.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hu)

/-- Section 10. The weighted adjoint field has a jointly
measurable representative, with spatial almost-everywhere agreement with every
minimizer at every realization. -/
theorem exists_jointlyMeasurable_weightedAdjointGradient
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {a : Ω → PDE.Vec d → PDE.Mat d} {μ M : Ω → ℝ}
    (ha : Measurable fun z : Ω × PDE.Vec d => a z.1 z.2)
    (h : ∀ ω, EllipticOn U (a ω) (μ ω) (M ω)) (p q : PDE.Vec d) :
    ∃ Y : Ω → PDE.Vec d → PDE.Vec d, Measurable (fun z : Ω × PDE.Vec d => Y z.1 z.2) ∧
      ∀ ω (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d), IsSolenoidalZero U g →
        IsLeast (cgEnergies U (a ω) p q) (cgEnergy U (a ω) (fun x => p + φ.grad x)
          (fun x => q + g x)) →
        ∀ᵐ x ∂volume.restrict U, Y ω x = weightedAdjointGradient (a ω x) (p + φ.grad x) (q + g x) := by
  obtain ⟨X, hX, hrep⟩ := exists_jointlyMeasurable_minimizer hU hUb hne ha h p q
  let A (z : Ω × PDE.Vec d) := a z.1 z.2
  let P (z : Ω × PDE.Vec d) : PDE.Vec d := X z ∘ Sum.inl
  let Q (z : Ω × PDE.Vec d) : PDE.Vec d := X z ∘ Sum.inr
  have hP : Measurable P := Measurable.of_eval fun i => (measurable_pi_apply (Sum.inl i)).comp hX
  have hQ : Measurable Q := Measurable.of_eval fun i => (measurable_pi_apply (Sum.inr i)).comp hX
  have hs : Measurable (fun z => PDE.symmPart (A z)) := measurable_symmPart.comp ha
  have hk : Measurable (fun z => PDE.skewPart (A z)) := measurable_skewPart.comp ha
  have hi : Measurable (fun z => (PDE.symmPart (A z))⁻¹) := measurable_matrix_inv.comp hs
  have ht : Measurable (fun z => cgTheta (A z) (P z) (Q z)) :=
    measurable_mulVec_of_measurable hi (hQ.sub (measurable_mulVec_of_measurable hk hP))
  have hsqrt : Measurable (fun z => CFC.sqrt (PDE.symmPart (A z))) :=
    CFC.measurable_sqrt.comp hs
  have hv : Measurable (fun z => (1 / 2 : ℝ) • (P z - cgTheta (A z) (P z) (Q z))) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp (hP.sub ht)).const_mul (1 / 2)
  have hY : Measurable (fun z => weightedAdjointGradient (A z) (P z) (Q z)) :=
    measurable_mulVec_of_measurable hsqrt hv
  refine ⟨fun ω x => weightedAdjointGradient (A (ω, x)) (P (ω, x)) (Q (ω, x)), hY,
    fun ω φ g hg hmin => ?_⟩
  rw [cgEnergy_eq_setAverage_blockMatrix] at hmin
  filter_upwards [hrep ω φ g hg hmin] with x hx
  simp only [A, P, Q, hx, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- The weighted field also has a representative for the signed coefficient used in
Section 10. -/
theorem exists_jointlyMeasurable_signedWeightedAdjointGradient
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {a : Ω → PDE.Vec d → PDE.Mat d}
    (ha : Measurable fun z : Ω × PDE.Vec d => a z.1 z.2)
    (hc : ∀ ω, IsCGData U (a ω)) (transposed : Bool) (p q : PDE.Vec d) :
    let c := fun ω => deficitCoefficient transposed (a ω)
    ∃ Y : Ω → PDE.Vec d → PDE.Vec d, Measurable (fun z : Ω × PDE.Vec d => Y z.1 z.2) ∧
      ∀ ω (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d), IsSolenoidalZero U g →
        IsLeast (cgEnergies U (c ω) p q) (cgEnergy U (c ω) (fun x => p + φ.grad x)
          (fun x => q + g x)) →
        ∀ᵐ x ∂volume.restrict U, Y ω x = weightedAdjointGradient (c ω x) (p + φ.grad x) (q + g x) := by
  intro c
  have hm : Measurable (fun z : Ω × PDE.Vec d => c z.1 z.2) := by
    cases transposed
    · exact ha
    · exact continuous_id.matrix_transpose.measurable.comp ha
  have hEll (ω : Ω) : ∃ μ M : ℝ, EllipticOn U (c ω) μ M := by
    obtain ⟨μ, M, h⟩ := (isCGData_iff_exists_ellipticOn.mp (hc ω)).2.2
    obtain ⟨M', h'⟩ := h.deficitCoefficient transposed
    exact ⟨μ, M', h'⟩
  choose μ M hell using hEll
  exact exists_jointlyMeasurable_weightedAdjointGradient hU hUb hne hm hell p q

end IsotropicDrift.Foundations
