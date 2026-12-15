/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.MeasFields.OpenFamily
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.MeasFields.DirichletWeak
import IsotropicDrift.Foundations.MeasFields.Poincare
import IsotropicDrift.Foundations.MeasFields.Frame
import IsotropicDrift.Foundations.MeasFields.LpClass
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Measurability of linear Dirichlet solutions

Solutions of `-∇·(A ω ∇u + F ω) = s ω` in `U ω` with `u - g ω ∈ H¹₀(U ω)`
(`Construction.IsDirichletSolution`) have jointly measurable versions as soon as the data do, for a
measurable family `U ω` of bounded open sets (`MeasOpenSet`).  The coefficient is
bounded and coercive for each parameter separately; no uniformity of the constants, no symmetry
and no uniqueness statement is assumed.  The dimension is any `d ≥ 1`.

This is the Borel clause of the linear solves of `p.update` (Section 11) and of the
solution map of `u_γ` (Section 13).
-/

public section

open PDE MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift Construction
open scoped RoughDrift

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B0 : Set (PDE.Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-! ### The solution on a random open subset of a fixed bounded set -/

/-- The principal form of the extended coefficients depends measurably on the parameter. -/
private theorem measurable_principalForm (hB0 : IsOpen B0)
    {a : Ω → PDE.Vec d → PDE.Mat d} {κ M : Ω → ℝ}
    (ha : ∀ ω, IsBoundedCoercive (a ω) B0 (κ ω) (M ω))
    (ham : HasMeasVersion (volume.restrict B0) a) (v z : Rellich.H10HilbertGraph hB0) :
    Measurable fun ω => principalForm hB0 (ha ω) v z := by
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hB0 v
  obtain ⟨z, rfl⟩ := exists_toH10HilbertGraph hB0 z
  have hgrad : ∀ v : H10Function B0,
      HasMeasVersion (Ω := Ω) (volume.restrict B0) (fun _ => v.toH1Function.grad) := fun v =>
    HasMeasVersion.of_deterministic (aemeasurable_pi_iff.2 fun i =>
      (v.toH1Function.gradMemL2 i).aestronglyMeasurable.aemeasurable)
  simp only [principalForm_apply_rep]
  exact ((ham.matVecMul (hgrad v)).vecDot (hgrad z)).measurable_integral

/-- The load depends measurably on the parameter. -/
private theorem measurable_dirichletLoad (hB0 : IsOpen B0)
    {a : Ω → PDE.Vec d → PDE.Mat d} {κ M : Ω → ℝ}
    (ha : ∀ ω, IsBoundedCoercive (a ω) B0 (κ ω) (M ω))
    {s : Ω → PDE.Vec d → ℝ} {F Dg : Ω → PDE.Vec d → PDE.Vec d}
    (hs : ∀ ω, MemL2On B0 (s ω)) (hF : ∀ ω, MemVectorL2On B0 (F ω))
    (hDg : ∀ ω, MemVectorL2On B0 (Dg ω))
    (ham : HasMeasVersion (volume.restrict B0) a)
    (hsm : HasMeasVersion (volume.restrict B0) s)
    (hFm : HasMeasVersion (volume.restrict B0) F)
    (hDgm : HasMeasVersion (volume.restrict B0) Dg) (z : Rellich.H10HilbertGraph hB0) :
    Measurable fun ω => dirichletLoad hB0 (ha ω) (hs ω) (hF ω) (hDg ω) z := by
  obtain ⟨z, rfl⟩ := exists_toH10HilbertGraph hB0 z
  have hz : HasMeasVersion (Ω := Ω) (volume.restrict B0) (fun _ => z.toH1Function.toFun) :=
    HasMeasVersion.of_deterministic z.toH1Function.memL2.aestronglyMeasurable.aemeasurable
  have hgrad : HasMeasVersion (Ω := Ω) (volume.restrict B0) (fun _ => z.toH1Function.grad) :=
    HasMeasVersion.of_deterministic (aemeasurable_pi_iff.2 fun i =>
      (z.toH1Function.gradMemL2 i).aestronglyMeasurable.aemeasurable)
  simp only [dirichletLoad_apply]
  exact (((hsm.mul hz).measurable_integral).sub
    ((hFm.vecDot hgrad).measurable_integral)).sub
    (((ham.matVecMul hDgm).vecDot hgrad).measurable_integral)

/-- A Borel map into the energy space has measurable versions of its value and gradient. -/
private theorem hasMeasVersion_h10 (hB0 : IsOpen B0)
    [MeasurableSpace (Rellich.H10HilbertGraph hB0)] [BorelSpace (Rellich.H10HilbertGraph hB0)]
    {w : Ω → Rellich.H10HilbertGraph hB0} (hw : Measurable w) :
    HasMeasVersion (volume.restrict B0) (fun ω => (h10Value hB0 (w ω) : PDE.Vec d → ℝ)) ∧
      HasMeasVersion (volume.restrict B0)
        (fun ω => (h10Gradient hB0 (w ω) : PDE.Vec d → HilbertVec d)) := by
  constructor
  · borelize ↥(Lp ℝ 2 (volume.restrict B0))
    have hm : Measurable fun ω => (h10Value hB0 (w ω) : Lp ℝ 2 (volume.restrict B0)) :=
      (h10Value hB0).continuous.measurable.comp hw
    exact HasMeasVersion.of_measurable_Lp hm
  · borelize ↥(Lp (HilbertVec d) 2 (volume.restrict B0))
    have hm : Measurable fun ω =>
        (h10Gradient hB0 (w ω) : Lp (HilbertVec d) 2 (volume.restrict B0)) :=
      (h10Gradient hB0).continuous.measurable.comp hw
    exact HasMeasVersion.of_measurable_Lp hm

/-- The zero extension of `u - g` has measurable versions. -/
private theorem dirichlet_core_sub (hd : 0 < d) (hB0 : IsOpen B0)
    (hB0b : Bornology.IsBounded B0) {U : Ω → Set (PDE.Vec d)} (hU : MeasOpenSet U)
    (hUB : ∀ ω, U ω ⊆ B0)
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : HasMeasVersion volume (fun ω => (U ω).indicator (A ω)))
    (hF : HasMeasVersion volume (fun ω => (U ω).indicator (F ω)))
    (hs : HasMeasVersion volume (fun ω => (U ω).indicator (s ω)))
    (hDg : HasMeasVersion volume (fun ω => (U ω).indicator (Dg ω)))
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) (U ω) (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 (U ω) (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict (U ω)))
    (hu : ∀ ω, IsDirichletSolution (U ω) (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    HasMeasVersion (volume.restrict B0) (fun ω => (U ω).indicator (fun x => u ω x - g ω x)) ∧
      HasMeasVersion (volume.restrict B0)
        (fun ω => (U ω).indicator (toHilbertVecField fun x => Du ω x - Dg ω x)) := by
  classical
  have hUo : ∀ ω, IsOpen (U ω) := hU.isOpen
  have hUm : ∀ ω, MeasurableSet (U ω) := fun ω => (hUo ω).measurableSet
  have := secondCountableTopology_h10HilbertGraph hB0
  borelize ↥(Rellich.H10HilbertGraph hB0)
  have ha : ∀ ω, IsBoundedCoercive (extCoeff (U ω) (A ω)) B0 (min (κ ω) 1) (max (M ω) 1) :=
    fun ω => isBoundedCoercive_extCoeff (hUm ω) (hUB ω) (hAc ω)
  have hAm : HasMeasVersion (volume.restrict B0) (fun ω => extCoeff (U ω) (A ω)) := by
    have h := hA.piecewise (HasMeasVersion.of_deterministic (μ := volume)
      (f := fun _ : PDE.Vec d => (1 : PDE.Mat d)) aemeasurable_const) (A := U)
      hU.measurableSet_graph
    refine (h.restrict B0).congr fun ω => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U ω
    · change (if x ∈ U ω then (U ω).indicator (A ω) x else 1) = extCoeff (U ω) (A ω) x
      rw [ite_eq_left hx, indicator_of_mem hx, extCoeff_of_mem hx]
    · change (if x ∈ U ω then (U ω).indicator (A ω) x else 1) = extCoeff (U ω) (A ω) x
      rw [ite_eq_right hx, extCoeff_of_notMem hx]
  have hF' : ∀ ω, MemVectorL2On B0 ((U ω).indicator (F ω)) := fun ω =>
    memVectorL2On_indicator (hUm ω) (hUB ω) (hF2 ω)
  have hDg' : ∀ ω, MemVectorL2On B0 ((U ω).indicator (Dg ω)) := fun ω =>
    memVectorL2On_indicator (hUm ω) (hUB ω) (hu ω).2.1
  have hs' : ∀ ω, MemL2On B0 ((U ω).indicator (s ω)) := fun ω =>
    memLp_indicator_of_subset (hUm ω) (hUB ω) (hs2 ω)
  have hext := fun ω =>
    exists_zeroExtension_of_isDirichletSolution hB0 (hUo ω) (hUB ω) (hu ω)
  choose w hwcl hwv hwg using hext
  obtain ⟨e, hem, hemem, hedense⟩ := exists_testFrame hB0 hU
  have hwm : Measurable w := by
    refine measurable_coercive_solution_frame e hem (fun ω => principalForm hB0 (ha ω))
      (fun ω => dirichletLoad hB0 (ha ω) (hs' ω) (hF' ω) (hDg' ω))
      (measurable_principalForm hB0 ha hAm)
      (measurable_dirichletLoad hB0 ha hs' hF' hDg' hAm (hs.restrict B0) (hF.restrict B0)
        (hDg.restrict B0))
      (fun ω => exists_principalForm_coercive hd hB0 hB0b (lt_min (hκ ω) one_pos) (ha ω))
      w (fun ω => ?_) fun ω n => ?_
    · have h1 : closure (testGraphSet hB0 (U ω)) ⊆ closure (range fun n => e n ω) :=
        closure_minimal (hedense ω) isClosed_closure
      exact closure_mono Submodule.subset_span (h1 (hwcl ω))
    · exact principalForm_eq_dirichletLoad hB0 (hUo ω) (hUB ω) (hAc ω) (hF2 ω) (ha ω)
        (hs' ω) (hF' ω) (hDg' ω) (hu ω) (hwg ω) (hemem n ω)
  obtain ⟨hval, hder⟩ := hasMeasVersion_h10 hB0 hwm
  exact ⟨hval.congr hwv, hder.congr hwg⟩

/-- The core statement: a random open subset of a fixed bounded open set. -/
private theorem dirichlet_core (hd : 0 < d) (hB0 : IsOpen B0)
    (hB0b : Bornology.IsBounded B0) {U : Ω → Set (PDE.Vec d)} (hU : MeasOpenSet U)
    (hUB : ∀ ω, U ω ⊆ B0)
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : HasMeasVersion volume (fun ω => (U ω).indicator (A ω)))
    (hF : HasMeasVersion volume (fun ω => (U ω).indicator (F ω)))
    (hs : HasMeasVersion volume (fun ω => (U ω).indicator (s ω)))
    (hg : HasMeasVersion volume (fun ω => (U ω).indicator (g ω)))
    (hDg : HasMeasVersion volume (fun ω => (U ω).indicator (Dg ω)))
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) (U ω) (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 (U ω) (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict (U ω)))
    (hu : ∀ ω, IsDirichletSolution (U ω) (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    HasMeasVersion volume (fun ω => (U ω).indicator (u ω)) ∧
      HasMeasVersion volume (fun ω => (U ω).indicator (Du ω)) := by
  obtain ⟨hval, hder⟩ := dirichlet_core_sub hd hB0 hB0b hU hUB hA hF hs hDg hκ hAc hF2 hs2 hu
  have hglobal : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
      (f : Ω → PDE.Vec d → E),
      HasMeasVersion (volume.restrict B0) (fun ω => (U ω).indicator (f ω)) →
      HasMeasVersion volume (fun ω => (U ω).indicator (f ω)) := by
    intro E _ _ f h
    have h' := (HasMeasVersion.restrict_iff_indicator hB0.measurableSet).1 h
    refine h'.congr fun ω => Eventually.of_forall fun x => ?_
    rw [indicator_indicator, inter_eq_right.2 (hUB ω)]
  constructor
  · refine (hg.add (hglobal _ hval)).congr fun ω => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U ω
    · simp only [indicator_of_mem hx, add_sub_cancel]
    · simp only [indicator_of_notMem hx, add_zero]
  · have hder' : HasMeasVersion (volume.restrict B0)
        (fun ω => (U ω).indicator (fun x => Du ω x - Dg ω x)) := by
      refine (hder.comp (φ := HilbertVec.toVec)
        (show Continuous (fun v : HilbertVec d => v.toVec) from
          PiLp.continuous_ofLp 2 _).measurable).congr fun ω => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ U ω
      · simp only [indicator_of_mem hx]
        rfl
      · simp only [indicator_of_notMem hx]
        rfl
    refine (hDg.add (hglobal _ hder')).congr fun ω => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U ω
    · simp only [indicator_of_mem hx, add_sub_cancel]
    · simp only [indicator_of_notMem hx, add_zero]

/-! ### The general statements -/

/-- **Measurability of the linear Dirichlet solution on a random bounded open set.**

`U` is a measurable family of bounded open sets of `ℝ^d`, `d ≥ 1`; the data, cut off to `U ω`,
have jointly measurable versions; for each parameter the coefficient is bounded and coercive on
`U ω` (constants depending on the parameter), the flux `F ω` and the source `s ω` are in `L²`.
Then the solution `u ω` and its gradient, cut off to `U ω`, have jointly measurable versions. -/
theorem hasMeasVersion_dirichlet_randomDomain (hd : 0 < d) {U : Ω → Set (PDE.Vec d)}
    (hU : MeasOpenSet U) (hUb : ∀ ω, Bornology.IsBounded (U ω))
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : HasMeasVersion volume (fun ω => (U ω).indicator (A ω)))
    (hF : HasMeasVersion volume (fun ω => (U ω).indicator (F ω)))
    (hs : HasMeasVersion volume (fun ω => (U ω).indicator (s ω)))
    (hg : HasMeasVersion volume (fun ω => (U ω).indicator (g ω)))
    (hDg : HasMeasVersion volume (fun ω => (U ω).indicator (Dg ω)))
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) (U ω) (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 (U ω) (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict (U ω)))
    (hu : ∀ ω, IsDirichletSolution (U ω) (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    HasMeasVersion volume (fun ω => (U ω).indicator (u ω)) ∧
      HasMeasVersion volume (fun ω => (U ω).indicator (Du ω)) := by
  classical
  set T : ℕ → Set Ω := fun n => {ω | U ω ⊆ Metric.closedBall 0 n} with hT
  have hTm : ∀ n, MeasurableSet (T n) := by
    intro n
    have heq : T n = ⋂ q : (Fin d → ℚ) × (Fin d → ℚ),
        ({ω | ratBox q.1 q.2 ⊆ U ω}ᶜ ∪
          {_ω | ratBox q.1 q.2 ⊆ Metric.closedBall (0 : PDE.Vec d) n}) := by
      ext ω
      simp only [hT, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      constructor
      · intro h q
        rw [← imp_iff_not_or]
        exact fun hq => hq.trans h
      · intro h x hx
        obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset (hU.isOpen ω) hx
        rcases h (a, b) with h' | h'
        · exact absurd hsub h'
        · exact h' ⟨fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩
    rw [heq]
    exact MeasurableSet.iInter fun q =>
      (hU.measurableSet_ratBox_subset q.1 q.2).compl.union (MeasurableSet.const _)
  have hTcov : ∀ ω, ∃ n, ω ∈ T n := by
    intro ω
    obtain ⟨R, hR⟩ := (hUb ω).subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, hR.trans (Metric.closedBall_subset_closedBall hn)⟩
  have hcore : ∀ n, HasMeasVersion volume (fun ω : T n => (U ω).indicator (u ω)) ∧
      HasMeasVersion volume (fun ω : T n => (U ω).indicator (Du ω)) := by
    intro n
    have hsub : ∀ ω : T n, U ω ⊆ Metric.ball (0 : PDE.Vec d) ((n : ℝ) + 1) := fun ω =>
      ω.2.trans (Metric.closedBall_subset_ball (lt_add_one _))
    have hUn : MeasOpenSet (fun ω : T n => U ω) :=
      ⟨fun ω => hU.isOpen ω, fun a b =>
        measurable_subtype_coe (hU.measurableSet_ratBox_subset a b)⟩
    exact dirichlet_core (Ω := T n) hd (B0 := Metric.ball 0 ((n : ℝ) + 1)) Metric.isOpen_ball
      Metric.isBounded_ball (U := fun ω => U ω) hUn hsub (A := fun ω => A ω)
      (F := fun ω => F ω) (Dg := fun ω => Dg ω) (Du := fun ω => Du ω) (s := fun ω => s ω)
      (g := fun ω => g ω) (u := fun ω => u ω) (hA.subtype _) (hF.subtype _) (hs.subtype _)
      (hg.subtype _) (hDg.subtype _) (κ := fun ω => κ ω) (M := fun ω => M ω) (fun ω => hκ ω)
      (fun ω => hAc ω) (fun ω => hF2 ω) (fun ω => hs2 ω) (fun ω => hu ω)
  exact ⟨HasMeasVersion.of_param_cover hTm hTcov fun n => (hcore n).1,
    HasMeasVersion.of_param_cover hTm hTcov fun n => (hcore n).2⟩

end IsotropicDrift.Foundations.MeasFields
