/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Foundations.SolutionOperators.SobolevGraph
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.MeasFields.LpClass
import IsotropicDrift.Foundations.SolutionOperators.Measurability
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Rough-drift solutions with data given up to almost everywhere equality

`Foundations.SolutionOperators.measurable_weakSol` and `measurable_adjointSol` ask for jointly
measurable data.  Here the data only need measurable versions, and the conclusion is a measurable
version of the solution and of its gradient.  This is the form needed for the solution map of the
repair unit `u_γ` (Section 13), which solves the adjoint problem with unit boundary values.
-/

public section

open PDE MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift SolutionOperators

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- A Borel family of Sobolev classes has measurable versions of the representatives and of
their weak gradients. -/
theorem hasMeasVersion_of_measurable_sobolevClass (u : Ω → H1Function U)
    (hu : @Measurable Ω (H1HilbertGraph U) _ (borel _) fun ω => sobolevClass (u ω)) :
    HasMeasVersion (volume.restrict U) (fun ω => (u ω).toFun) ∧
      HasMeasVersion (volume.restrict U) (fun ω => (u ω).grad) := by
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  constructor
  · borelize ↥(Lp ℝ 2 (volume.restrict U))
    have hm : Measurable fun ω =>
        (H1HilbertGraph.valueCLM (sobolevClass (u ω)) : Lp ℝ 2 (volume.restrict U)) :=
      H1HilbertGraph.valueCLM.continuous.measurable.comp hu
    refine (HasMeasVersion.of_measurable_Lp hm).congr fun ω => ?_
    rw [H1HilbertGraph.valueCLM_apply]
    exact coeFn_sobolevClass_value (u ω)
  · borelize ↥(Lp (HilbertVec d) 2 (volume.restrict U))
    have hm : Measurable fun ω =>
        (H1HilbertGraph.gradientCLM (sobolevClass (u ω)) :
          Lp (HilbertVec d) 2 (volume.restrict U)) :=
      H1HilbertGraph.gradientCLM.continuous.measurable.comp hu
    have h := HasMeasVersion.of_measurable_Lp hm
    refine (h.comp (φ := HilbertVec.toVec)
      (show Continuous (fun v : HilbertVec d => v.toVec) from
        PiLp.continuous_ofLp 2 _).measurable).congr fun ω => ?_
    rw [H1HilbertGraph.gradientCLM_apply]
    filter_upwards [coeFn_sobolevClass_gradient (u ω)] with x hx
    rw [hx]
    rfl

/-- Replace the representative of an `H¹` function by an almost everywhere equal one. -/
private def h1WithFun (u : H1Function U) (f : Vec d → ℝ)
    (h : u.toFun =ᵐ[volume.restrict U] f) : H1Function U where
  toFun := f
  grad := u.grad
  memL2 := MemLp.ae_eq h u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := fun i φ h1 h2 h3 => by
    rw [← u.hasWeakGradient i φ h1 h2 h3]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]

private theorem isBoundedCoercive_congr {c c' : Vec d → Mat d} {κ M : ℝ}
    (hc : IsBoundedCoercive c U κ M) (hm : ∀ i j, Measurable fun x => c' x i j)
    (h : c' =ᵐ[volume.restrict U] c) : IsBoundedCoercive c' U κ M := by
  refine ⟨fun i j => (hm i j).aestronglyMeasurable, hc.bound_nonneg, ?_, ?_⟩
  · filter_upwards [hc.bound, h] with x hx he
    rwa [he]
  · filter_upwards [hc.coercive, h] with x hx he
    rwa [he]

private theorem memDriftLpOn_congr {e e' : Vec d → Vec d} (he : MemDriftLpOn U e)
    (hm : Measurable e') (h : e' =ᵐ[volume.restrict U] e) : MemDriftLpOn U e' := by
  refine ⟨hm.aestronglyMeasurable, MemLp.ae_eq ?_ he.2⟩
  filter_upwards [h] with x hx
  rw [hx]

/-- **Primal rough-drift solutions** `-∇·c∇u + e·∇u = f`, `u - g ∈ H¹₀(U)`, with data given up
to a.e. equality. -/
theorem hasMeasVersion_weakSol (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {c : Ω → CoeffField d} {e : Ω → Vec d → Vec d} {f : Ω → Vec d → ℝ}
    (hc : HasMeasVersion (volume.restrict U) c) (he : HasMeasVersion (volume.restrict U) e)
    (hf : HasMeasVersion (volume.restrict U) f) (g u : Ω → H1Function U)
    (hg : HasMeasVersion (volume.restrict U) (fun ω => (g ω).toFun))
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (hf₂ : ∀ ω, MemL2On U (f ω)) (htrace : ∀ ω, SameTrace (u ω) (g ω))
    (hu : ∀ ω, IsWeakSol U (c ω) (e ω) (f ω) 0 (u ω)) :
    HasMeasVersion (volume.restrict U) (fun ω => (u ω).toFun) ∧
      HasMeasVersion (volume.restrict U) (fun ω => (u ω).grad) := by
  obtain ⟨C, hCm, hC⟩ := hc
  obtain ⟨E, hEm, hE⟩ := he
  obtain ⟨Φ, hΦm, hΦ⟩ := hf
  obtain ⟨Γ, hΓm, hΓ⟩ := hg
  have hcB' : ∀ ω, IsBoundedCoercive (fun x => C (ω, x)) U (κ ω) (M ω) := fun ω =>
    isBoundedCoercive_congr (hcB ω) (fun i j =>
      (Measurable.eval (Measurable.eval (hCm.comp measurable_prodMk_left)))) (hC ω)
  have heB' : ∀ ω, MemDriftLpOn U (fun x => E (ω, x)) := fun ω =>
    memDriftLpOn_congr (heB ω) (hEm.comp measurable_prodMk_left) (hE ω)
  have hf₂' : ∀ ω, MemL2On U (fun x => Φ (ω, x)) := fun ω => MemLp.ae_eq (hΦ ω).symm (hf₂ ω)
  set g' : Ω → H1Function U := fun ω => h1WithFun (g ω) (fun x => Γ (ω, x)) (hΓ ω).symm
  have htrace' : ∀ ω, SameTrace (u ω) (g' ω) := by
    intro ω
    obtain ⟨v, h1, h2⟩ := htrace ω
    refine ⟨v, ?_, h2⟩
    filter_upwards [h1, hΓ ω] with x hx hy
    change (u ω).toFun x - Γ (ω, x) = v.toFun x
    rw [hy]
    exact hx
  have hu' : ∀ ω, IsWeakSol U (fun x => C (ω, x)) (fun x => E (ω, x)) (fun x => Φ (ω, x)) 0
      (u ω) := by
    intro ω φ
    obtain ⟨hi1, hi2, heq⟩ := hu ω φ
    have e1 : (fun x => vecDot (matVecMul (C (ω, x)) ((u ω).grad x)) (φ.grad x))
        =ᵐ[volume.restrict U]
          fun x => vecDot (matVecMul (c ω x) ((u ω).grad x)) (φ.grad x) := by
      filter_upwards [hC ω] with x hx
      rw [hx]
    have e2 : (fun x => vecDot (E (ω, x)) ((u ω).grad x) * φ.toFun x)
        =ᵐ[volume.restrict U] fun x => vecDot (e ω x) ((u ω).grad x) * φ.toFun x := by
      filter_upwards [hE ω] with x hx
      rw [hx]
    have e3 : (fun x => Φ (ω, x) * φ.toFun x) =ᵐ[volume.restrict U]
        fun x => f ω x * φ.toFun x := by
      filter_upwards [hΦ ω] with x hx
      rw [hx]
    refine ⟨hi1.congr e1.symm, hi2.congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_congr_ae e3]
    exact heq
  exact hasMeasVersion_of_measurable_sobolevClass u
    (measurable_weakSol hd hU hUb (c := fun ω x => C (ω, x)) (e := fun ω x => E (ω, x)) hCm hEm
      hκ hcB' heB' (f := fun ω x => Φ (ω, x)) hΦm hf₂' g' u hΓm htrace' hu')

/-- **Adjoint rough-drift solutions with unit boundary values**, with data given up to a.e.
equality (the repair unit `u_γ`, Section 13). -/
theorem hasMeasVersion_adjointSol (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {c : Ω → CoeffField d} {e : Ω → Vec d → Vec d}
    (hc : HasMeasVersion (volume.restrict U) c) (he : HasMeasVersion (volume.restrict U) e)
    (u : Ω → H1Function U) {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω)) (heB : ∀ ω, MemDriftLpOn U (e ω))
    (htrace : ∀ ω, ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, (u ω).toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, (u ω).grad x = w.grad x)
    (hu : ∀ ω, IsWeakAdjointSol (c ω) (e ω) U (u ω)) :
    HasMeasVersion (volume.restrict U) (fun ω => (u ω).toFun) ∧
      HasMeasVersion (volume.restrict U) (fun ω => (u ω).grad) := by
  obtain ⟨C, hCm, hC⟩ := hc
  obtain ⟨E, hEm, hE⟩ := he
  have hcB' : ∀ ω, IsBoundedCoercive (fun x => C (ω, x)) U (κ ω) (M ω) := fun ω =>
    isBoundedCoercive_congr (hcB ω) (fun i j =>
      (Measurable.eval (Measurable.eval (hCm.comp measurable_prodMk_left)))) (hC ω)
  have heB' : ∀ ω, MemDriftLpOn U (fun x => E (ω, x)) := fun ω =>
    memDriftLpOn_congr (heB ω) (hEm.comp measurable_prodMk_left) (hE ω)
  have hu' : ∀ ω, IsWeakAdjointSol (fun x => C (ω, x)) (fun x => E (ω, x)) U (u ω) := by
    intro ω φ
    obtain ⟨hi1, hi2, heq⟩ := hu ω φ
    have e1 : (fun x => vecDot (matVecMul (C (ω, x)).transpose ((u ω).grad x)) (φ.grad x))
        =ᵐ[volume.restrict U]
          fun x => vecDot (matVecMul (c ω x).transpose ((u ω).grad x)) (φ.grad x) := by
      filter_upwards [hC ω] with x hx
      rw [hx]
    have e2 : (fun x => vecDot (E (ω, x)) (φ.grad x) * (u ω).toFun x)
        =ᵐ[volume.restrict U] fun x => vecDot (e ω x) (φ.grad x) * (u ω).toFun x := by
      filter_upwards [hE ω] with x hx
      rw [hx]
    refine ⟨hi1.congr e1.symm, hi2.congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2]
    exact heq
  exact hasMeasVersion_of_measurable_sobolevClass u
    (measurable_adjointSol hd hU hUb (c := fun ω x => C (ω, x)) (e := fun ω x => E (ω, x)) hCm
      hEm hκ hcB' heB' u htrace hu')

end IsotropicDrift.Foundations.MeasFields
