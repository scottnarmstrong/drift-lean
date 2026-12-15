/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Foundations.SolutionOperators.SobolevGraph
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import IsotropicDrift.Foundations.SolutionOperators.AdjointStability
import IsotropicDrift.Foundations.SolutionOperators.MeasurableSobolev
import IsotropicDrift.Foundations.SolutionOperators.CompactStability
import IsotropicDrift.Foundations.SolutionOperators.MeasurableForms
import IsotropicDrift.Foundations.SolutionOperators.MeasurableInversion
import PDEFoundation.Sobolev.H1.Mean

/-!
# Measurability of rough-drift solutions

Fixed evaluations of the weak form are measurable integrals. Countably
many such evaluations recover the Sobolev class of the solution by the
Fredholm estimate at each parameter.
-/

public section

open PDE MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift
open scoped RoughDrift

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {U : Set (Vec d)}
  {c : Ω → CoeffField d} {e : Ω → Vec d → Vec d} {κ M : Ω → ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private theorem measurable_form (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (z w : Rellich.H10HilbertGraph hU) :
    Measurable fun ω => (principalForm hU (hcB ω) + driftForm hd hU hUb (heB ω)) z w := by
  have h (ω : Ω) : (principalForm hU (hcB ω) + driftForm hd hU hUb (heB ω)) z w =
      physicalIntoDual hd hU hUb (hcB ω) (heB ω) (h10Gradient hU z) w :=
    congrArg (fun T : Rellich.H10HilbertGraph hU →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ =>
      T z w) (physical_form_eq hd hU hUb (hcB ω) (heB ω)).symm
  simpa only [h] using measurable_physicalIntoDual_apply hd hU hUb hc he hcB heB (h10Gradient hU z) w

omit [MeasurableSpace Ω] in
private theorem physical_lower_bounds (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (ω : Ω) (hκ : 0 < κ ω)
    (hcB : IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : MemDriftLpOn U (e ω)) :
    let T := principalForm hU hcB + driftForm hd hU hUb heB
    ∃ δ > 0, ∀ z, δ * ‖z‖ ≤ ‖T z‖ ∧ δ * ‖z‖ ≤ ‖T.flip z‖ := by
  intro T
  let V := Rellich.H10HilbertGraph hU
  have hobt := exists_equiv_principal_add_drift hd hU hUb hκ hcB heB
  obtain ⟨A, hA⟩ := hobt
  let C := ‖A.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hl (z : V) : C⁻¹ * ‖z‖ ≤ ‖T z‖ := by
    have hAz : toDual ℝ V (A z) = T z := by
      ext w : 1
      exact hA z w
    have hn : ‖A z‖ = ‖T z‖ := by rw [← hAz, LinearIsometryEquiv.norm_map]
    have h := A.symm.toContinuousLinearMap.le_opNorm (A z)
    change ‖A.symm (A z)‖ ≤ _ at h
    rw [A.symm_apply_apply, hn] at h
    rw [← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  exact ⟨C⁻¹, inv_pos.mpr hC, fun z => ⟨hl z, lower_bound_flip T A hA (inv_pos.mpr hC) hl z⟩⟩

private theorem measurable_correction (hU : IsOpen U)
    (T : Ω → Rellich.H10HilbertGraph hU →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ)
    (F : Ω → Rellich.H10HilbertGraph hU →L[ℝ] ℝ) (w : Ω → H10Function U)
    (hT : ∀ v z, Measurable fun ω => T ω v z)
    (hF : ∀ z, Measurable fun ω => F ω z)
    (hw : ∀ ω, T ω (toH10HilbertGraph hU (w ω)) = F ω)
    (hb : ∀ ω, ∃ δ > 0, ∀ z, δ * ‖z‖ ≤ ‖T ω z‖) :
    @Measurable Ω (H1HilbertGraph U) _ (borel _)
      (fun ω => (toH10HilbertGraph hU (w ω) : H1HilbertGraph U)) := by
  let V := Rellich.H10HilbertGraph hU
  let : SecondCountableTopology (H1HilbertAmbient U) := inferInstance
  let : SecondCountableTopology (H1HilbertGraph U) :=
    inferInstanceAs (SecondCountableTopology ↥(h1HilbertSubmodule U))
  let : SecondCountableTopology V :=
    inferInstanceAs (SecondCountableTopology ↥(Rellich.h10HilbertClosedSubmodule hU).toSubmodule)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  have h := measurable_of_dual_equation T F (fun ω => toH10HilbertGraph hU (w ω)) hT hF hw hb
  exact ((Rellich.h10HilbertClosedSubmodule hU).toSubmodule.subtypeL.continuous.measurable).comp h

private theorem measurable_lift_eval (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (g : Ω → H1Function U)
    (hg : @Measurable Ω (H1HilbertGraph U) _ (borel _) (fun ω => sobolevClass (g ω)))
    (z : Rellich.H10HilbertGraph hU) :
    Measurable fun ω => physicalIntoDual hd hU hUb (hcB ω) (heB ω)
      (g ω).gradMemL2.toHilbertVectorLp z := by
  let G := HilbertVectorLp U 2
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  let K : G → Ω → ℝ := fun a ω => physicalIntoDual hd hU hUb (hcB ω) (heB ω) a z
  have hK : Measurable (Function.uncurry K) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω =>
      (apply ℝ ℝ z).continuous.comp (physicalIntoDual hd hU hUb (hcB ω) (heB ω)).continuous)
      (fun a => measurable_physicalIntoDual_apply hd hU hUb hc he hcB heB a z)
  have hG := H1HilbertGraph.gradientCLM.continuous.measurable.comp hg
  have h := hK.comp (hG.prodMk measurable_id)
  change Measurable (fun ω =>
    physicalIntoDual hd hU hUb (hcB ω) (heB ω) (H1HilbertGraph.gradientCLM (sobolevClass (g ω))) z) at h
  simpa only [H1HilbertGraph.gradientCLM_apply, sobolevClass_gradient] using h

/-- With jointly measurable coefficients, drift, lift values and source, the
primal solutions form a Borel map into H¹. The bounds may vary with the parameter. -/
theorem measurable_weakSol (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    {f : Ω → Vec d → ℝ} (hf : Measurable (Function.uncurry f))
    (hf₂ : ∀ ω, MemL2On U (f ω)) (g u : Ω → H1Function U)
    (hg : Measurable fun p : Ω × Vec d => (g p.1).toFun p.2)
    (htrace : ∀ ω, SameTrace (u ω) (g ω))
    (hu : ∀ ω, IsWeakSol U (c ω) (e ω) (f ω) 0 (u ω)) :
    @Measurable Ω (H1HilbertGraph U) _ (borel _) (fun ω => sobolevClass (u ω)) := by
  classical
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  let : SecondCountableTopology (H1HilbertAmbient U) := inferInstance
  let : SecondCountableTopology (H1HilbertGraph U) :=
    inferInstanceAs (SecondCountableTopology ↥(h1HilbertSubmodule U))
  choose w hw hwg using htrace
  let T := fun ω => principalForm hU (hcB ω) + driftForm hd hU hUb (heB ω)
  let F := fun ω => sourceIntoDual hU ((hf₂ ω).toLp (f ω)) -
    physicalIntoDual hd hU hUb (hcB ω) (heB ω) (g ω).gradMemL2.toHilbertVectorLp
  have hg' := measurable_sobolevClass hU g hg
  have hF (z : Rellich.H10HilbertGraph hU) : Measurable fun ω => F ω z :=
    (measurable_sourceIntoDual_apply hU hf hf₂ z).sub
      (measurable_lift_eval hd hU hUb hc he hcB heB g hg' z)
  have hm := measurable_correction hU T F w (measurable_form hd hU hUb hc he hcB heB)
    hF (fun ω => primal_correction_eq hd hU hUb (hcB ω) (heB ω) (hf₂ ω) (hu ω) (hw ω) (hwg ω))
    (fun ω => by
      have hobt := physical_lower_bounds hd hU hUb ω (hκ ω) (hcB ω) (heB ω)
      obtain ⟨δ, hδ, hb⟩ := hobt
      exact ⟨δ, hδ, fun z => (hb z).1⟩)
  have hEq : (fun ω => sobolevClass (u ω)) =
      (fun ω => sobolevClass (g ω)) + (fun ω => (toH10HilbertGraph hU (w ω) : H1HilbertGraph U)) := by
    funext ω
    rw [Pi.add_apply]
    exact sobolevClass_eq_add hU (hw ω) (hwg ω)
  rw [hEq]
  exact hg'.add hm

/-- Jointly measurable coefficients and drift give a Borel unit-trace
adjoint solution in H¹, with parameter-dependent coefficient bounds. -/
theorem measurable_adjointSol (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (u : Ω → H1Function U)
    (htrace : ∀ ω, ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, (u ω).toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, (u ω).grad x = w.grad x)
    (hu : ∀ ω, IsWeakAdjointSol (c ω) (e ω) U (u ω)) :
    @Measurable Ω (H1HilbertGraph U) _ (borel _) (fun ω => sobolevClass (u ω)) := by
  classical
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  let : SecondCountableTopology (H1HilbertAmbient U) := inferInstance
  let : SecondCountableTopology (H1HilbertGraph U) :=
    inferInstanceAs (SecondCountableTopology ↥(h1HilbertSubmodule U))
  choose w hw hwg using htrace
  let T := fun ω => (principalForm hU (hcB ω) + driftForm hd hU hUb (heB ω)).flip
  let he₂ := fun ω => memVectorL2On_of_memDriftLpOn hd hUb (heB ω)
  let F := fun ω => -fluxIntoDual hU (he₂ ω).toHilbertVectorLp
  let g : H1Function U := H1Function.const 1
  have hF (z : Rellich.H10HilbertGraph hU) : Measurable fun ω => F ω z :=
    (measurable_fluxIntoDual_apply hU he he₂ z).neg
  have hm := measurable_correction hU T F w (fun v z =>
    measurable_form hd hU hUb hc he hcB heB z v)
    hF (fun ω => adjoint_correction_eq hd hU hUb (hcB ω) (heB ω) (hu ω) (hw ω) (hwg ω))
    (fun ω => by
      have hobt := physical_lower_bounds hd hU hUb ω (hκ ω) (hcB ω) (heB ω)
      obtain ⟨δ, hδ, hb⟩ := hobt
      exact ⟨δ, hδ, fun z => (hb z).2⟩)
  have hwg' (ω : Ω) : ∀ᵐ x ∂volumeOn U, (u ω).grad x - g.grad x = (w ω).grad x := by
    filter_upwards [hwg ω] with x hx
    change (u ω).grad x - 0 = (w ω).grad x
    rw [sub_zero, hx]
  have hg : Measurable (fun _ : Ω => sobolevClass g) := measurable_const
  have hEq : (fun ω => sobolevClass (u ω)) =
      (fun _ => sobolevClass g) + (fun ω => (toH10HilbertGraph hU (w ω) : H1HilbertGraph U)) := by
    funext ω
    rw [Pi.add_apply]
    exact sobolevClass_eq_add hU (hw ω) (hwg' ω)
  rw [hEq]
  exact hg.add hm

private theorem memL2On_of_bounded_test (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {φ : Vec d → ℝ} (hφ : Measurable φ) (hφB : ∃ K : ℝ, ∀ x ∈ U, ‖φ x‖ ≤ K) :
    MemL2On U φ := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨K, hK⟩ := hφB
  exact (memLp_top_of_bound hφ.aestronglyMeasurable K
    ((ae_restrict_mem hU.measurableSet).mono hK)).mono_exponent le_top

/-- The value and each weak derivative of the primal solution, paired with
any bounded Borel test, are measurable in the jointly measurable data. -/
theorem measurable_weakSol_observations (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    {f : Ω → Vec d → ℝ} (hf : Measurable (Function.uncurry f))
    (hf₂ : ∀ ω, MemL2On U (f ω)) (g u : Ω → H1Function U)
    (hg : Measurable fun p : Ω × Vec d => (g p.1).toFun p.2)
    (htrace : ∀ ω, SameTrace (u ω) (g ω))
    (hu : ∀ ω, IsWeakSol U (c ω) (e ω) (f ω) 0 (u ω))
    {φ : Vec d → ℝ} (hφ : Measurable φ) (hφB : ∃ K : ℝ, ∀ x ∈ U, ‖φ x‖ ≤ K) :
    (Measurable fun ω => ∫ x in U, φ x * (u ω).toFun x) ∧
      ∀ i : Fin d, Measurable fun ω => ∫ x in U, φ x * (u ω).grad x i :=
  measurable_sobolev_observations u
    (measurable_weakSol hd hU hUb hc he hκ hcB heB hf hf₂ g u hg htrace hu)
    (memL2On_of_bounded_test hU hUb hφ hφB)

/-- The corresponding value and derivative observations of the unit-trace
adjoint solution are measurable. -/
theorem measurable_adjointSol_observations (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (u : Ω → H1Function U)
    (htrace : ∀ ω, ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, (u ω).toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, (u ω).grad x = w.grad x)
    (hu : ∀ ω, IsWeakAdjointSol (c ω) (e ω) U (u ω))
    {φ : Vec d → ℝ} (hφ : Measurable φ) (hφB : ∃ K : ℝ, ∀ x ∈ U, ‖φ x‖ ≤ K) :
    (Measurable fun ω => ∫ x in U, φ x * (u ω).toFun x) ∧
      ∀ i : Fin d, Measurable fun ω => ∫ x in U, φ x * (u ω).grad x i :=
  measurable_sobolev_observations u (measurable_adjointSol hd hU hUb hc he hκ hcB heB u htrace hu)
    (memL2On_of_bounded_test hU hUb hφ hφB)

end

end IsotropicDrift.Foundations.SolutionOperators
