/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity

/-! # The stage factors `Z_j` and the last hit date (Section 14)

`Z_j = H₀^{N^core_j(z)}` off the core hit event `E_j` (it is `1` off the contact event, where
`N^core_j = 0`) and `Z_j = 1` on `E_j`; `b` is the largest date `j ≤ t` with `E_j`, and `0`
if there is none.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

open scoped Classical in
/-- `Z_j` at a realization (Section 14): `H₀^{N^core_j(z)}` off `E_j`, `1` on `E_j`, `H₀ = 2 C_shell`. -/
noncomputable def lastHitZ (p : ConstructionParams d) (kit : Kit d) (run : Run d) (j : ℕ)
    (z : Fin d → ℤ) (ω : Realization d) : ℝ≥0∞ :=
  if ω ∈ coreHitEvent p kit run j z then 1
  else ENNReal.ofReal ((2 * p.K.cShell) ^ contactCores p kit run j z ω)

open scoped Classical in
/-- The last date `b ≤ t` with `ω ∈ E_b`; `0` if there is none (Section 14). -/
noncomputable def lastHitDate (p : ConstructionParams d) (kit : Kit d) (run : Run d) (t : ℕ)
    (z : Fin d → ℤ) (ω : Realization d) : ℕ :=
  Nat.findGreatest (fun j => ω ∈ coreHitEvent p kit run j z) t

theorem lastHitDate_le (p : ConstructionParams d) (kit : Kit d) (run : Run d) (t : ℕ)
    (z : Fin d → ℤ) (ω : Realization d) : lastHitDate p kit run t z ω ≤ t := by
  classical
  exact Nat.findGreatest_le t

theorem notMem_coreHitEvent_of_lastHitDate_lt {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {t : ℕ} {z : Fin d → ℤ} {ω : Realization d} {j : ℕ}
    (hbj : lastHitDate p kit run t z ω < j) (hjt : j ≤ t) :
    ω ∉ coreHitEvent p kit run j z := by
  classical
  intro h
  exact Nat.findGreatest_is_greatest hbj hjt h

theorem contactCores_eq_zero_of_notMem {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {j : ℕ} {z : Fin d → ℤ} {ω : Realization d} (h : ω ∉ contactEvent p kit run j z) :
    contactCores p kit run j z ω = 0 := by
  have : contactGroups p kit run j z ω = ∅ := by
    ext γ
    simp only [mem_empty_iff_false, iff_false]
    intro hγ
    exact h ⟨γ, hγ⟩
  unfold contactCores
  rw [this]
  simp

/-- For `j < 9` no group is admitted at `j`, so `Z_j = 1` (Section 14). -/
theorem lastHitZ_eq_one_of_lt {p : ConstructionParams d} {kit : Kit d} {run : Run d} {j : ℕ}
    {z : Fin d → ℤ} (hj : j < 9) (ω : Realization d) : lastHitZ p kit run j z ω = 1 := by
  unfold lastHitZ
  have hE : ω ∉ coreHitEvent p kit run j z := fun h => by have := h.1; omega
  have hW : ω ∉ contactEvent p kit run j z := by
    rintro ⟨γ, hγ, _⟩
    have := hγ.1
    omega
  simp only [hE, ↓reduceIte, contactCores_eq_zero_of_notMem hW, pow_zero, ENNReal.ofReal_one]

/-- `Z_j^q ≤ 1 + 1_{𝒲_j} H₀^{qN}` for `q ≥ 0` (Section 14). -/
theorem lastHitZ_rpow_le {p : ConstructionParams d} {kit : Kit d} {run : Run d} {j : ℕ}
    {z : Fin d → ℤ} (hH : 0 ≤ 2 * p.K.cShell) {q : ℝ} (hq : 0 ≤ q) (ω : Realization d) :
    lastHitZ p kit run j z ω ^ q ≤ 1 + (contactEvent p kit run j z).indicator
      (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^ (q * (contactCores p kit run j z ω : ℝ)))) ω := by
  unfold lastHitZ
  by_cases hE : ω ∈ coreHitEvent p kit run j z
  · simp only [hE, ↓reduceIte, ENNReal.one_rpow]
    exact le_self_add
  · simp only [hE, ↓reduceIte]
    by_cases hW : ω ∈ contactEvent p kit run j z
    · rw [Set.indicator_of_mem hW, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hH _) hq,
        ← Real.rpow_natCast, ← Real.rpow_mul hH, mul_comm (contactCores p kit run j z ω : ℝ) q]
      exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem hW, contactCores_eq_zero_of_notMem hW]
      simp

end IsotropicDrift.Construction

end
