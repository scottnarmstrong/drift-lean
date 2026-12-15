/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import IsotropicDrift.Foundations.MeasTools.Selection
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Measurable observables of coercive minimizers

The measurability step in Section 10.
A countable family of trial fields gives measurable approximate minimizers.
The energy gap controls the difference of their observables from the
observable of the exact minimizer on each coefficient realization.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace IsotropicDrift.Foundations.ContractionClaim

/-- A real observable of a minimizer factors measurably through the parameters
of the trial energies and trial observables if the energy gap controls the
observable. Continuity of the energy and the gap bound are needed only at
the parameter where this factorization is evaluated. -/
theorem exists_measurable_observable_of_energy_gap
    {A H : Type*} [MeasurableSpace A] [TopologicalSpace H] [SeparableSpace H] [Nonempty H]
    (F G : A → H → ℝ)
    (hF : ∀ u, Measurable (fun a => F a u))
    (hG : ∀ u, Measurable (fun a => G a u)) :
    ∃ f : A → ℝ, Measurable f ∧
      ∀ (a : A) (u : H) (C : ℝ), 0 ≤ C →
        Continuous (F a) → (∀ v, F a u ≤ F a v) →
        (∀ v, |G a v - G a u| ≤ C * Real.sqrt (F a v - F a u)) → f a = G a u := by
  classical
  let t := denseSeq H
  let m := fun a => ⨅ j, F a (t j)
  have hm : Measurable m := Measurable.iInf fun j => hF (t j)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  let p := fun n a j => F a (t j) < m a + ε n
  have hp (n j : ℕ) : MeasurableSet {a | p n a j} :=
    measurableSet_lt (hF (t j)) (hm.add measurable_const)
  let p' := fun n a j => p n a j ∨ (¬ ∃ i, p n a i) ∧ j = 0
  have hp' (n j : ℕ) : MeasurableSet {a | p' n a j} := by
    have hn : MeasurableSet {a | ¬ ∃ i, p n a i} := by
      rw [show {a | ¬ ∃ i, p n a i} = (⋃ i, {a | p n a i})ᶜ by ext a; simp]
      exact (MeasurableSet.iUnion (hp n)).compl
    by_cases hj : j = 0
    · change MeasurableSet {a | p n a j ∨ (¬ ∃ i, p n a i) ∧ j = 0}
      simp only [hj, and_true]
      exact (hp n 0).union hn
    · change MeasurableSet {a | p n a j ∨ (¬ ∃ i, p n a i) ∧ j = 0}
      simp only [hj, and_false, or_false]
      exact hp n j
  have hex (n : ℕ) (a : A) : ∃ j, p' n a j := by
    by_cases h : ∃ j, p n a j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  choose j hj hjp _ using fun n => measurable_least_index (p' n) (hp' n) (hex n)
  let f := fun a => limsup (fun n => G a (t (j n a))) atTop
  refine ⟨f, Measurable.limsup (fun n =>
    measurable_apply_countable_index (hj n) (fun i a => G a (t i)) (fun i => hG (t i))), ?_⟩
  intro a u C hC hFc hmin hgap
  have hma : m a = F a u := by
    have he : (⨅ v : Set.range t, F a v) = ⨅ v, F a v :=
      (denseRange_denseSeq H).ciInf' hFc
    calc
      _ = ⨅ v : Set.range t, F a v := by
        apply congrArg sInf
        ext e
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨⟨t i, mem_range_self i⟩, rfl⟩
        · rintro ⟨⟨_, i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
      _ = ⨅ v, F a v := he
      _ = _ := le_antisymm (ciInf_le ⟨F a u, by rintro _ ⟨v, rfl⟩; exact hmin v⟩ u)
        (le_ciInf hmin)
  have htest (n : ℕ) : ∃ i, p n a i :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (m a) (hε n))
  have hstep (n : ℕ) : F a (t (j n a)) - F a u ≤ ε n := by
    have h := (hjp n a).resolve_right fun hh => hh.1 (htest n)
    change F a (t (j n a)) < m a + ε n at h
    rw [hma] at h
    exact sub_le_iff_le_add.mpr (by linarith only [h])
  have hdist (n : ℕ) : dist (G a (t (j n a))) (G a u) ≤ C * Real.sqrt (ε n) := by
    rw [Real.dist_eq]
    exact (hgap _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hstep n)) hC)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hεlim
  rw [Real.sqrt_zero] at hsqrt
  have hzero := hsqrt.const_mul C
  rw [mul_zero] at hzero
  have ht : Tendsto (fun n => G a (t (j n a))) atTop (𝓝 (G a u)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hdist hzero)
  exact ht.limsup_eq

end IsotropicDrift.Foundations.ContractionClaim

end
