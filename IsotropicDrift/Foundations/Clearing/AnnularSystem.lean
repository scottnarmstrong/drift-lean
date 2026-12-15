/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The simultaneous annular equations

Section 8 of an earlier version. Dates increase with ball size, so
the system is solved by descending dates.
-/

public section

namespace IsotropicDrift.Foundations.Clearing

open PDE MeasureTheory
open scoped BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The common cutoff `θ_j` at date `j` in Section 4 of an earlier version. -/
@[expose] noncomputable def generationCutoff (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (j : ℕ) (x : Vec d) : ℝ := by
  classical
  exact 1 - ∑ i ∈ Finset.univ.filter (fun i => date i = j), ζ i x

/-- The intervening cutoff product `P_{jℓ}`, with both endpoints omitted. -/
@[expose] noncomputable def interveningCutoff (θ : ℕ → Vec d → ℝ) (j ℓ : ℕ)
    (x : Vec d) : ℝ :=
  ∏ m ∈ Finset.Ioo j ℓ, θ m x

/-- The incoming current `Y_j` of `e.annular.3`. The input corrections
`h` are the zero-extended individual crescent gradients. -/
@[expose] noncomputable def incomingCurrent (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d) (j k : ℕ) :
    Vec d → Vec d := fun x => by
  classical
  let θ := generationCutoff date ζ
  exact interveningCutoff θ j k x • G₀ x +
    ∑ ℓ ∈ Finset.Ioo j k, interveningCutoff θ j ℓ x •
      ∑ i ∈ Finset.univ.filter (fun i => date i = ℓ), h i x

private theorem interval_succ_eq_insert {j k : ℕ} (hjk : j + 1 < k) :
    Finset.Ioo j k = insert (j + 1) (Finset.Ioo (j + 1) k) := by
  ext m
  simp only [Finset.mem_Ioo, Finset.mem_insert]
  omega

private theorem interveningCutoff_step (θ : ℕ → Vec d → ℝ) {j k : ℕ}
    (hjk : j + 1 < k) (x : Vec d) :
    interveningCutoff θ j k x = θ (j + 1) x * interveningCutoff θ (j + 1) k x := by
  simp only [interveningCutoff, interval_succ_eq_insert hjk,
    Finset.prod_insert (by simp : j + 1 ∉ Finset.Ioo (j + 1) k)]

private theorem interveningCutoff_next (θ : ℕ → Vec d → ℝ) (j : ℕ) (x : Vec d) :
    interveningCutoff θ j (j + 1) x = 1 := by
  have hempty : Finset.Ioo j (j + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    simp only [Finset.mem_Ioo]
    omega
  simp only [interveningCutoff, hempty, Finset.prod_empty]

/-- Updating the current from date `j + 1` to the next lower date
multiplies by the cutoff of that date and adds its crescent gradients
(Section 4 of an earlier version). -/
theorem incomingCurrent_step (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d) {j k : ℕ} (hjk : j + 1 < k)
    (x : Vec d) :
    incomingCurrent date ζ G₀ h j k x =
      generationCutoff date ζ (j + 1) x • incomingCurrent date ζ G₀ h (j + 1) k x +
        ∑ i ∈ Finset.univ.filter (fun i => date i = j + 1), h i x := by
  classical
  let θ := generationCutoff date ζ
  let H (m : ℕ) : Vec d := ∑ i ∈ Finset.univ.filter (fun i => date i = m), h i x
  change interveningCutoff θ j k x • G₀ x +
      (∑ m ∈ Finset.Ioo j k, interveningCutoff θ j m x • H m) =
    θ (j + 1) x • (interveningCutoff θ (j + 1) k x • G₀ x +
      ∑ m ∈ Finset.Ioo (j + 1) k, interveningCutoff θ (j + 1) m x • H m) + H (j + 1)
  have hs : (∑ m ∈ Finset.Ioo j k, interveningCutoff θ j m x • H m) =
      H (j + 1) + θ (j + 1) x •
        (∑ m ∈ Finset.Ioo (j + 1) k, interveningCutoff θ (j + 1) m x • H m) := by
    rw [interval_succ_eq_insert hjk,
      Finset.sum_insert (by simp : j + 1 ∉ Finset.Ioo (j + 1) k),
      interveningCutoff_next, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [interveningCutoff_step θ (Finset.mem_Ioo.mp hm).1, mul_smul]
  rw [hs, interveningCutoff_step θ hjk, mul_smul, smul_add]
  abel

/-- Off the union of the update supports, the formula in `e.annular.3`
continues to equal the incoming round field. -/
theorem incomingCurrent_eq_seed_of_vanishing {x : Vec d}
    (date : ι → ℕ) (ζ : ι → Vec d → ℝ) (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d)
    (hζ : ∀ i, ζ i x = 0) (hh : ∀ i, h i x = 0) (j k : ℕ) :
    incomingCurrent date ζ G₀ h j k x = G₀ x := by
  have hc (m : ℕ) : generationCutoff date ζ m x = 1 := by
    simp only [generationCutoff, hζ, Finset.sum_const_zero, sub_zero]
  have hP (m : ℕ) : interveningCutoff (generationCutoff date ζ) j m x = 1 := by
    exact Finset.prod_eq_one fun a _ => hc a
  simp only [incomingCurrent, hP, one_smul, hh, Finset.sum_const_zero, add_zero]

end IsotropicDrift.Foundations.Clearing
