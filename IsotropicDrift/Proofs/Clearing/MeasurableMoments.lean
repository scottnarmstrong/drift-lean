/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import IsotropicDrift.Proofs.FixedObstacle.BorelStages
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Measurability from pairings with a moving dense family

For the parameterized Neumann problem, the family consists of the
restrictions of a countable dense family of ambient smooth gradients.
-/

public section

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace IsotropicDrift.Construction

private theorem measurable_first_index {X : Type*} [MeasurableSpace X]
    (P : ℕ → X → Prop) (hP : ∀ i, MeasurableSet {x | P i x})
    (hex : ∀ x, ∃ i, P i x) : Measurable fun x => @Nat.find (fun i => P i x) (Classical.decPred _) (hex x) := by
  classical
  apply measurable_to_countable'
  intro i
  have hPi (j : ℕ) : MeasurableSet {x | j < i → ¬P j x} := by
    by_cases hj : j < i
    · simp only [hj, true_implies]
      exact (hP j).compl
    · simp [hj]
  have hE : MeasurableSet ({x | P i x} ∩ ⋂ j, {x | j < i → ¬P j x}) :=
    (hP i).inter (MeasurableSet.iInter hPi)
  convert hE using 1
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter, Nat.find_eq_iff]

/-- Pairings with a countable moving family determine a Borel map when
the family itself is measurable and can approximate the vector at each
parameter. This form needs no choice of orthonormal frames. -/
theorem measurable_of_dense_moving_moments {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {G : X → H} {v : ℕ → X → H}
    (hv : ∀ i, Measurable (v i))
    (hMom : ∀ i, Measurable fun x => ⟪G x, v i x⟫_ℝ)
    (hApprox : ∀ x, G x ∈ closure (range fun i => v i x)) :
    Measurable G := by
  classical
  let a (i : ℕ) (x : X) := 2 * ⟪G x, v i x⟫_ℝ - ‖v i x‖ ^ 2
  have ha (i : ℕ) : Measurable (a i) :=
    ((hMom i).const_mul 2).sub ((hv i).norm.pow_const _)
  have he (x : X) (i : ℕ) : ‖G x - v i x‖ ^ 2 = ‖G x‖ ^ 2 - a i x := by
    rw [norm_sub_sq_real]
    dsimp [a]
    ring
  have hBound (x : X) (i : ℕ) : a i x ≤ ‖G x‖ ^ 2 := by
    linarith only [he x i, sq_nonneg ‖G x - v i x‖]
  have hDist (x : X) (ε : ℝ) (hε : 0 < ε) : ∃ i, ‖G x - v i x‖ < ε := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hApprox x) ε hε
    exact ⟨i, by simpa only [dist_eq_norm, dist_comm (G x) (v i x)] using hi⟩
  have hSup (x : X) : (⨆ i, a i x) = ‖G x‖ ^ 2 := by
    refine le_antisymm (ciSup_le (hBound x)) ?_
    by_contra! h
    let ε := Real.sqrt (‖G x‖ ^ 2 - ⨆ i, a i x)
    have hε : 0 < ε := Real.sqrt_pos.mpr (sub_pos.mpr h)
    obtain ⟨i, hi⟩ := hDist x ε hε
    have hh := pow_lt_pow_left₀ hi (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (sub_pos.mpr h).le, he] at hh
    have hb : BddAbove (range fun i => a i x) := ⟨_, by rintro _ ⟨j, rfl⟩; exact hBound x j⟩
    linarith only [hh, le_ciSup hb i]
  have hNorm : Measurable (fun x => ‖G x‖ ^ 2) := by
    simp_rw [← hSup]
    exact Measurable.iSup ha
  have hSq (i : ℕ) : Measurable (fun x => ‖G x - v i x‖ ^ 2) := by
    simp_rw [he]
    exact hNorm.sub (ha i)
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hChoose (n : ℕ) (x : X) : ∃ i, ‖G x - v i x‖ ^ 2 < ε n ^ 2 := by
    obtain ⟨i, hi⟩ := hDist x (ε n) (hε n)
    exact ⟨i, pow_lt_pow_left₀ hi (norm_nonneg _) two_ne_zero⟩
  let idx (n : ℕ) (x : X) := Nat.find (hChoose n x)
  have hIdx (n : ℕ) : Measurable (idx n) :=
    measurable_first_index _ (fun i => measurableSet_lt (hSq i) measurable_const) (hChoose n)
  have hV (n : ℕ) : Measurable (fun x => v (idx n x) x) :=
    measurable_by_countable_cases (idx n) (fun i => (hIdx n) (measurableSet_singleton i)) hv
  apply measurable_of_tendsto_metrizable hV
  rw [tendsto_pi_nhds]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hi := Nat.find_spec (hChoose n x)
  have hh : ‖G x - v (idx n x) x‖ ≤ ε n := by
    by_contra! h
    exact hi.not_ge (pow_le_pow_left₀ (hε n).le h.le _)
  rw [dist_comm, dist_eq_norm]
  exact hh

end IsotropicDrift.Construction
