/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Integrals
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.UpdateMeasStep.Caratheodory
import Mathlib.Topology.Instances.Rat

/-!
# Measurable events defined by quantifiers over a random open set

* `measurableSet_forall_mem_le`: for a random open set `U ω` with measurable graph and two
  Carathéodory functions `a, b` (jointly measurable, continuous in `x`), `∀ x ∈ U ω, a ω x ≤ b ω x`
  is a measurable event: it suffices to test the rational points (the violation set is open).
* `measurableSet_disjoint_open`: two random open sets with measurable graphs are disjoint on a
  measurable event.
* `measurableSet_ae_restrict_eq_zero`: `∀ᵐ x ∂ volume.restrict (A ω), F ω x = 0`.
* `measurable_avgLpNorm_random`: the volume-normalized `L^p` norm over a random set.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

open IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The rational points of `ℝ^d`, as a countable dense family. -/
private theorem denseRange_ratPoint :
    DenseRange (fun y : Fin d → ℚ => (fun i => (y i : ℝ) : PDE.Vec d)) :=
  DenseRange.piMap (fun _ : Fin d => Rat.denseRange_cast (𝕜 := ℝ))

/-- Membership of a fixed point in a random set with measurable graph is a measurable event. -/
theorem measurableSet_mem_graph {U : Ω → Set (PDE.Vec d)}
    (hg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ U q.1}) (x : PDE.Vec d) :
    MeasurableSet {ω | x ∈ U ω} :=
  hg.preimage (measurable_id.prodMk measurable_const)

/-- **A pointwise inequality on a random open set is a measurable event.** -/
theorem measurableSet_forall_mem_le {U : Ω → Set (PDE.Vec d)} (hU : ∀ ω, IsOpen (U ω))
    (hg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ U q.1}) {a b : Ω → PDE.Vec d → ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hac : ∀ ω, Continuous (a ω)) (hbc : ∀ ω, Continuous (b ω)) :
    MeasurableSet {ω | ∀ x ∈ U ω, a ω x ≤ b ω x} := by
  have heq : {ω | ∀ x ∈ U ω, a ω x ≤ b ω x} =
      ⋂ y : Fin d → ℚ, ({ω | (fun i => (y i : ℝ) : PDE.Vec d) ∈ U ω}ᶜ ∪
        {ω | a ω (fun i => (y i : ℝ)) ≤ b ω (fun i => (y i : ℝ))}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h y
      by_cases hy : (fun i => (y i : ℝ) : PDE.Vec d) ∈ U ω
      · exact Or.inr (h _ hy)
      · exact Or.inl hy
    · intro h x hx
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen (U ω ∩ {y | b ω y < a ω y}) :=
        (hU ω).inter (isOpen_lt (hbc ω) (hac ω))
      obtain ⟨y, hy⟩ := denseRange_ratPoint.exists_mem_open hopen ⟨x, hx, hlt⟩
      rcases h y with h1 | h1
      · exact h1 hy.1
      · exact absurd h1 (not_le.2 hy.2)
  rw [heq]
  refine MeasurableSet.iInter fun y => (measurableSet_mem_graph hg _).compl.union ?_
  exact measurableSet_le (ha.comp (measurable_id.prodMk measurable_const))
    (hb.comp (measurable_id.prodMk measurable_const))

/-- **Disjointness of two random open sets is a measurable event.** -/
theorem measurableSet_disjoint_open {U V : Ω → Set (PDE.Vec d)} (hU : ∀ ω, IsOpen (U ω))
    (hV : ∀ ω, IsOpen (V ω)) (hgU : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ U q.1})
    (hgV : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ V q.1}) :
    MeasurableSet {ω | Disjoint (U ω) (V ω)} := by
  have heq : {ω | Disjoint (U ω) (V ω)} =
      ⋂ y : Fin d → ℚ, ({ω | (fun i => (y i : ℝ) : PDE.Vec d) ∈ U ω}ᶜ ∪
        {ω | (fun i => (y i : ℝ) : PDE.Vec d) ∈ V ω}ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h y
      by_cases hy : (fun i => (y i : ℝ) : PDE.Vec d) ∈ U ω
      · exact Or.inr fun hy' => Set.disjoint_left.1 h hy hy'
      · exact Or.inl hy
    · intro h
      rw [Set.disjoint_left]
      intro x hxU hxV
      obtain ⟨y, hy⟩ := denseRange_ratPoint.exists_mem_open ((hU ω).inter (hV ω)) ⟨x, hxU, hxV⟩
      rcases h y with h1 | h1
      · exact h1 hy.1
      · exact h1 hy.2
  rw [heq]
  exact MeasurableSet.iInter fun y =>
    (measurableSet_mem_graph hgU _).compl.union (measurableSet_mem_graph hgV _).compl

/-- **`F ω = 0` a.e. on a random set** is a measurable event. -/
theorem measurableSet_ae_restrict_eq_zero {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) {F : Ω → PDE.Vec d → PDE.Vec d}
    (hF : HasMeasVersion volume F) :
    MeasurableSet {ω | ∀ᵐ x ∂volume.restrict (A ω), F ω x = 0} := by
  have h := (hF.indicator hA).measurableSet_ae (S := {q : PDE.Vec d × PDE.Vec d | q.2 = 0})
    (measurableSet_eq_fun measurable_snd measurable_const)
  have heq : {ω | ∀ᵐ x ∂volume.restrict (A ω), F ω x = 0} =
      {ω | ∀ᵐ x, (x, (A ω).indicator (F ω) x) ∈ {q : PDE.Vec d × PDE.Vec d | q.2 = 0}} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [ae_restrict_iff' (HasMeasVersion.measurableSet_section hA ω)]
    refine eventually_congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A ω
    · simp [hx]
    · simp [hx, Set.indicator_of_notMem]
  rw [heq]
  exact h

/-- **The volume-normalized `L^p` norm over a random set** (finite positive exponent). -/
theorem measurable_avgLpNorm_random {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) {F : Ω → PDE.Vec d → ℝ}
    (hF : HasMeasVersion volume F) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    Measurable fun ω => avgLpNorm p (A ω) (F ω) := by
  have h1 := HasMeasVersion.measurable_measure_section (μ := (volume : Measure (PDE.Vec d))) hA
  have h2 := HasMeasVersion.measurable_eLpNorm_restrict (μ := (volume : Measure (PDE.Vec d))) hA hF p
  have heq : (fun ω => avgLpNorm p (A ω) (F ω)) =
      fun ω => (volume (A ω))⁻¹ ^ (1 / p).toReal * eLpNorm (F ω) p (volume.restrict (A ω)) := by
    funext ω
    unfold avgLpNorm
    rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
    exact (hF.aestronglyMeasurable ω).restrict
  rw [heq]
  exact (h1.inv.pow_const _).mul h2

/-- The volume-normalized `L^p` norm over a random set contained in a fixed set `B`, of a field
with a measurable version on `B` only. -/
theorem measurable_avgLpNorm_random_on {B : Set (PDE.Vec d)} {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) (hAB : ∀ ω, A ω ⊆ B)
    {F : Ω → PDE.Vec d → ℝ} (hF : HasMeasVersion (volume.restrict B) F) {p : ℝ≥0∞}
    (hp : p ≠ ⊤) : Measurable fun ω => avgLpNorm p (A ω) (F ω) := by
  have h1 := HasMeasVersion.measurable_measure_section (μ := (volume : Measure (PDE.Vec d))) hA
  have h2 := HasMeasVersion.measurable_eLpNorm_restrict
    (μ := (volume.restrict B : Measure (PDE.Vec d))) hA hF p
  have heq : (fun ω => avgLpNorm p (A ω) (F ω)) =
      fun ω => (volume (A ω))⁻¹ ^ (1 / p).toReal *
        eLpNorm (F ω) p ((volume.restrict B).restrict (A ω)) := by
    funext ω
    unfold avgLpNorm
    rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul, Measure.restrict_restrict_of_subset (hAB ω)]
    exact (hF.aestronglyMeasurable ω).mono_measure
      (Measure.restrict_mono (hAB ω) le_rfl)
  rw [heq]
  exact (h1.inv.pow_const _).mul h2

/-- Every `L^p` seminorm over a fixed set `A ⊆ B` of a field with a measurable version on `B`. -/
theorem measurable_eLpNorm_fixed_on {B A : Set (PDE.Vec d)} (hAB : A ⊆ B)
    (hA : MeasurableSet A) {F : Ω → PDE.Vec d → ℝ} (hF : HasMeasVersion (volume.restrict B) F)
    (p : ℝ≥0∞) : Measurable fun ω => eLpNorm (F ω) p (volume.restrict A) := by
  have h2 := HasMeasVersion.measurable_eLpNorm_restrict
    (μ := (volume.restrict B : Measure (PDE.Vec d))) (A := fun _ : Ω => A)
    (measurable_snd hA) hF p
  simpa only [Measure.restrict_restrict_of_subset hAB] using h2

end IsotropicDrift.Proofs.UpdateMeasStep

end
