/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Proofs.Moments1.StageProduct
import IsotropicDrift.Proofs.MomentsClose.BallAverage
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

/-! # Measurability of `M_j = sup_{z+□₀} (ρ_j ∨ ρ_j⁻¹)` (Section 14)

The sup over the closed unit cube of the continuous positive function `ρ_j ∨ ρ_j⁻¹` is the sup over a
countable dense subset. Each point value `ρ_j(q)`, `q` in the open cube of side 2 about `z`, is the
limit of ball averages, which are local integrals of the state; by (Loc) they are measurable for
`F_{m}(U^{(R)})` on the realization space, and by `exists_fieldSigma_event` they are almost-everywhere
measurable on the sampling space. This is the measurability of `M_j` "as in the proof of
`l.separated`(i)", from the library (Loc) property `IsLocalState` of the state.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

/-- A real function of the realization which is measurable for `F_m(V)` on the realization space is
almost everywhere measurable on the sampling space. -/
theorem aemeasurable_realize_of_local {Lam : ℝ} {m : ℕ} {V : Set (PDE.Vec d)}
    (henv : IsRandomEnvironment a bs) (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {F : Realization d → ℝ}
    (hF : Measurable[realSigmaOn Lam m V] (fun ω : RealSpace d Lam => F ω.1)) :
    AEMeasurable (fun ω => F (realize a bs ω)) P := by
  refine NullMeasurable.aemeasurable (fun S hS => ?_)
  obtain ⟨B, hB, he⟩ := exists_fieldSigma_event m V hX (E := F ⁻¹' S) (hF hS)
  exact ⟨B, Foundations.fieldSigma_le henv _ _ _ hB, he⟩

private theorem cube_two_facts (z : Fin d → ℤ) :
    IsOpen (cube (latticePoint z) 2) ∧ Bornology.IsBounded (cube (latticePoint z) 2) ∧
      closure (cube (latticePoint z) 1) ⊆ cube (latticePoint z) 2 := by
  refine ⟨Foundations.PoincareForms.isOpen_cube _ 2, ?_, ?_⟩
  · rw [Foundations.PoincareForms.cube_eq_metric_ball _ (by norm_num : (0 : ℝ) < 2)]
    exact Metric.isBounded_ball
  · rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos]
    intro x hx i hi'
    have h := hx i hi'
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The point values of a local state's density are almost everywhere measurable. -/
theorem aemeasurable_rho_point {Lam : ℝ} {m : ℕ} {R : ℝ} {st : Realization d → State d}
    (henv : IsRandomEnvironment a bs) (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    (hLoc : IsLocalState Lam m R st) (hcont : ∀ ω, Continuous (st ω).fields.rho)
    (z : Fin d → ℤ) {q : PDE.Vec d} (hq : q ∈ cube (latticePoint z) 2) :
    AEMeasurable (fun ω => (st (realize a bs ω)).fields.rho q) P := by
  obtain ⟨ho, hb, -⟩ := cube_two_facts z
  set U := cube (latticePoint z) 2 with hU
  have hmeas : ∀ n, AEMeasurable (fun ω => ballAverageAt U ho.measurableSet q n
      (fun E => ∫ x in E.1, (st (realize a bs ω)).fields.rho x)) P := by
    intro n
    refine aemeasurable_realize_of_local (V := thicken R U) (m := m) henv hX
      (F := fun ω => ballAverageAt U ho.measurableSet q n
        (fun E => ∫ x in E.1, (st ω).fields.rho x)) ?_
    have h1 : Measurable[realSigmaOn Lam m (thicken R U)]
        (fun ω : RealSpace d Lam => ∫ x in (ballDatumAt U ho.measurableSet q n).1,
          (st ω.1).fields.rho x) :=
      (measurable_pi_apply (none : Option (Fin d × Fin d))).comp
        ((measurable_pi_apply (ballDatumAt U ho.measurableSet q n)).comp (hLoc U ho hb).1)
    exact h1.const_mul _
  refine aemeasurable_of_tendsto_metrizable_ae atTop hmeas
    (Eventually.of_forall fun ω => ?_)
  exact tendsto_ballAverageAt ho hq (hcont (realize a bs ω))

/-- `M_j` is almost everywhere measurable: the sup over the closed unit cube of `ρ ∨ ρ⁻¹`. -/
theorem aemeasurable_supOsc_of_local {Lam : ℝ} {m : ℕ} {R : ℝ} {st : Realization d → State d}
    (henv : IsRandomEnvironment a bs) (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    (hLoc : IsLocalState Lam m R st) (hcont : ∀ ω, Continuous (st ω).fields.rho)
    (hpos : ∀ ω x, 0 < (st ω).fields.rho x) (z : Fin d → ℤ) :
    AEMeasurable (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
      (fun x => (st (realize a bs ω)).fields.rho x)) P := by
  obtain ⟨-, -, hcl⟩ := cube_two_facts z
  set S := closure (cube (latticePoint z) 1) with hS
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hsup : ∀ ω, Moments1.sup_osc S (fun x => (st (realize a bs ω)).fields.rho x) =
      ⨆ q ∈ D, ENNReal.ofReal (max ((st (realize a bs ω)).fields.rho q)
        ((st (realize a bs ω)).fields.rho q)⁻¹) := by
    intro ω
    set g : PDE.Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (max ((st (realize a bs ω)).fields.rho x)
      ((st (realize a bs ω)).fields.rho x)⁻¹) with hg
    have hgc : Continuous g := by
      refine ENNReal.continuous_ofReal.comp ?_
      exact (hcont _).max ((hcont _).inv₀ fun x => (hpos _ x).ne')
    apply le_antisymm
    · refine iSup₂_le fun x hx => ?_
      have hclosed : IsClosed {y | g y ≤ ⨆ q ∈ D, g q} := isClosed_le hgc continuous_const
      have hDsub : D ⊆ {y | g y ≤ ⨆ q ∈ D, g q} := fun q hq =>
        le_iSup₂ (f := fun q _ => g q) q hq
      exact hclosed.closure_subset_iff.2 hDsub (hSD hx)
    · exact iSup₂_le fun q hq => le_iSup₂_of_le q (hDS hq) le_rfl
  have : (fun ω => Moments1.sup_osc S (fun x => (st (realize a bs ω)).fields.rho x)) =
      fun ω => ⨆ q ∈ D, ENNReal.ofReal (max ((st (realize a bs ω)).fields.rho q)
        ((st (realize a bs ω)).fields.rho q)⁻¹) := funext hsup
  rw [this]
  refine AEMeasurable.biSup D hDc fun q hq => ?_
  have hp := aemeasurable_rho_point henv hX hLoc hcont z (hcl (hDS hq))
  exact ENNReal.measurable_ofReal.comp_aemeasurable (hp.max hp.inv)

end IsotropicDrift.Construction

end
