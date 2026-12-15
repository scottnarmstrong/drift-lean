/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Attachment
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Borel closure and star-center tests

The condition defining the density centers in Section 8 can be tested using countable dense sets of endpoints and
segment parameters.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

/-- The membership relation for a measurable family of the paper's
open balls. -/
theorem measurableSet_eBall_family {c : A → Vec d} {R : A → ℝ}
    (hc : Measurable c) (hR : Measurable R) :
    MeasurableSet {q : A × Vec d | q.2 ∈ eBall (c q.1) (R q.1)} :=
  measurableSet_lt (continuous_vecEuclideanNorm.measurable.comp
    (measurable_snd.sub (hc.comp measurable_fst))) (hR.comp measurable_fst)

private theorem open_test_dense {V : Set (Vec d)} (hV : IsOpen V) (x : Vec d) :
    x ∈ closure V ↔ ∀ r : ℚ, 0 < r → ∃ i : ℕ, denseSeq (Vec d) i ∈ V ∧
      dist x (denseSeq (Vec d) i) < (r : ℝ) := by
  constructor
  · intro hx r hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (r : ℝ) hr'
    have hne : (V ∩ Metric.ball x (r : ℝ)).Nonempty :=
      ⟨y, hy, Metric.mem_ball'.mpr hxy⟩
    obtain ⟨i, hq⟩ := (denseRange_denseSeq (Vec d)).exists_mem_open
      (hV.inter Metric.isOpen_ball) hne
    exact ⟨i, hq.1, Metric.mem_ball'.mp hq.2⟩
  · intro h
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hrt⟩ := exists_rat_btwn hε
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr
    obtain ⟨i, hiV, hxi⟩ := h r hr'
    exact ⟨denseSeq (Vec d) i, hiV, hxi.trans hrt⟩

/-- The closures of a jointly measurable open-set family have a
jointly measurable graph. -/
theorem measurableSet_closure_family {V : A → Set (Vec d)}
    (hV : ∀ a, IsOpen (V a)) (hm : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1}) :
    MeasurableSet {q : A × Vec d | q.2 ∈ closure (V q.1)} := by
  let P (r : {r : ℚ // 0 < r}) (i : ℕ) :=
    {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1 ∧ dist q.2 (denseSeq (Vec d) i) < (r.1 : ℝ)}
  have hP (r : {r : ℚ // 0 < r}) (i : ℕ) : MeasurableSet (P r i) :=
    (hm.preimage (measurable_fst.prodMk measurable_const)).inter
      (measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_snd)
        measurable_const)
  have he : {q : A × Vec d | q.2 ∈ closure (V q.1)} = ⋂ r, ⋃ i, P r i := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact (open_test_dense (hV q.1) q.2).trans ⟨fun h r => h r.1 r.2, fun h r hr => h ⟨r, hr⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun r => MeasurableSet.iUnion (hP r)

private noncomputable def segmentParameter : ℕ → Set.Icc (0 : ℝ) 1 :=
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  denseSeq _

private theorem sweepCenters_iff_dense {V : Set (Vec d)} (hV : IsOpen V) (x : Vec d) :
    x ∈ sweepCenters V ↔ ∀ i j : ℕ, denseSeq (Vec d) i ∈ V →
      (1 - (segmentParameter j).1) • x + (segmentParameter j).1 • denseSeq (Vec d) i ∈ closure V :=
          by
  constructor
  · intro hx i j hy
    exact hx (subset_closure hy) (sub_nonneg.mpr (segmentParameter j).2.2)
      (segmentParameter j).2.1 (sub_add_cancel _ _)
  · intro h
    have hT (i : ℕ) (hi : denseSeq (Vec d) i ∈ V) (t : Icc (0 : ℝ) 1) :
        (1 - t.1) • x + t.1 • denseSeq (Vec d) i ∈ closure V := by
      let F : Icc (0 : ℝ) 1 → Vec d := fun t => (1 - t.1) • x + t.1 • denseSeq (Vec d) i
      have hF : Continuous F := by unfold F; fun_prop
      have hC : IsClosed (F ⁻¹' closure V) := isClosed_closure.preimage hF
      have hR : range segmentParameter ⊆ F ⁻¹' closure V := by
        rintro _ ⟨j, rfl⟩
        exact h i j hi
      have hD : DenseRange segmentParameter := by
        have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
        unfold segmentParameter
        exact denseRange_denseSeq _
      exact closure_minimal hR hC (hD t)
    intro y hy s t hs ht hst
    have ht' : t ≤ 1 := by linarith only [hs, hst]
    let F : Vec d → Vec d := fun y => (1 - t) • x + t • y
    have hF : Continuous F := by unfold F; fun_prop
    have hC : IsClosed (F ⁻¹' closure V) := isClosed_closure.preimage hF
    have hD : V ⊆ closure (range (denseSeq (Vec d)) ∩ V) := by
      rw [inter_comm]
      exact (denseRange_denseSeq (Vec d)).open_subset_closure_inter hV
    have hSub : range (denseSeq (Vec d)) ∩ V ⊆ F ⁻¹' closure V := by
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact hT i hi ⟨t, ht, ht'⟩
    have hY : F y ∈ closure V :=
      closure_minimal (hD.trans (closure_minimal hSub hC)) hC hy
    have he : s = 1 - t := by linarith only [hst]
    rw [he]
    exact hY

/-- For an open parent region depending measurably on the data, the
joint star-center relation in Section 8 is Borel. -/
theorem measurableSet_sweepCenters_family {V : A → Set (Vec d)}
    (hV : ∀ a, IsOpen (V a)) (hm : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1}) :
    MeasurableSet {q : A × Vec d | q.2 ∈ sweepCenters (V q.1)} := by
  let P (i j : ℕ) := {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1 →
    (1 - (segmentParameter j).1) • q.2 + (segmentParameter j).1 • denseSeq (Vec d) i ∈ closure
        (V q.1)}
  have hP (i j : ℕ) : MeasurableSet (P i j) := by
    let F (q : A × Vec d) :=
      (1 - (segmentParameter j).1) • q.2 + (segmentParameter j).1 • denseSeq (Vec d) i
    have hF : Measurable F :=
      (measurable_snd.const_smul (1 - (segmentParameter j).1)).add_const
        ((segmentParameter j).1 • denseSeq (Vec d) i)
    have hY := (measurableSet_closure_family hV hm).preimage (measurable_fst.prodMk hF)
    have hX : MeasurableSet {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1} :=
      hm.preimage (measurable_fst.prodMk measurable_const :
        Measurable fun q : A × Vec d => (q.1, denseSeq (Vec d) i))
    change MeasurableSet {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1 → F q ∈ closure (V q.1)}
    have he : {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1 → F q ∈ closure (V q.1)} =
        {q : A × Vec d | denseSeq (Vec d) i ∈ V q.1}ᶜ ∪
          (fun a => (a.1, F a)) ⁻¹' {q : A × Vec d | q.2 ∈ closure (V q.1)} := by
      ext q
      exact imp_iff_not_or
    rw [he]
    exact hX.compl.union hY
  have he : {q : A × Vec d | q.2 ∈ sweepCenters (V q.1)} = ⋂ i, ⋂ j, P i j := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    exact sweepCenters_iff_dense (hV q.1) q.2
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter (hP i)

end IsotropicDrift.Foundations.SweepCore
