/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.Moments1.StageFactors
public import IsotropicDrift.Proofs.Moments1.StageProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From the stage factors to `M_t ≤ 2 M_b ∏ Z_j`, and to `densityMomentAt` (Section 14)

`stage_product_bound` is "multiplying the factors of the stages `b+1, …, t`" (Section 14) at one
realization; `densityMomentAt_le_lintegral_two_mul` is "the quantity to bound is at most
`E[2 M_t^Υ]`" (Section 14).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (Section 14) at one realization `ω'`. The hypotheses are the stage identity `ρ_j = χ_j g_j ρ_{j-1}`
on the observation set `S`, the bound `|log χ_j| ≤ l_j` with `∑ l_j ≤ log 2`, `g_j = 1` for
`j ≤ 8`, and `0 < g_j ≤ H₀^{N_j}`, `g_j⁻¹ ≤ H₀^{N_j}` for `9 ≤ j` off `E_j`
(`unit_factor_bound`). -/
theorem stage_product_bound {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    (z : Fin d → ℤ) (t : ℕ) (ω' : Realization d) {S : Set (PDE.Vec d)}
    (ρ χ g : ℕ → PDE.Vec d → ℝ) (l : ℕ → ℝ)
    (hρ : ∀ j, j ≤ t → ∀ x ∈ S, 0 < ρ j x)
    (hχ : ∀ j, 1 ≤ j → j ≤ t → ∀ x ∈ S, 0 < χ j x ∧ |Real.log (χ j x)| ≤ l j)
    (hg9 : ∀ j, j < 9 → ∀ x ∈ S, g j x = 1)
    (hgbd : ∀ j, 9 ≤ j → j ≤ t → ω' ∉ coreHitEvent p kit run j z → ∀ x ∈ S,
      0 < g j x ∧ g j x ≤ (2 * p.K.cShell) ^ contactCores p kit run j z ω' ∧
        (g j x)⁻¹ ≤ (2 * p.K.cShell) ^ contactCores p kit run j z ω')
    (hrel : ∀ j, 1 ≤ j → j ≤ t → ∀ x ∈ S, ρ j x = χ j x * g j x * ρ (j - 1) x)
    (hlsum : ∀ b, ∑ j ∈ Ioc b t, l j ≤ Real.log 2) :
    Moments1.sup_osc S (ρ t) ≤
      2 * Moments1.sup_osc S (ρ (lastHitDate p kit run t z ω')) *
        ∏ j ∈ (Icc 9 t).filter (lastHitDate p kit run t z ω' < ·), lastHitZ p kit run j z ω' := by
  set b := lastHitDate p kit run t z ω' with hb
  refine Moments1.sup_osc_hstep (Z := fun j => lastHitZ p kit run j z ω') b t hρ
    (fun j h1 h2 => hχ j (by omega) h2) ?_ (fun j h1 h2 => hrel j (by omega) h2)
    (lastHitDate_le p kit run t z ω') (hlsum b) (fun j hj => lastHitZ_eq_one_of_lt hj ω')
  intro j hbj hjt x hx
  by_cases hj9 : j < 9
  · rw [lastHitZ_eq_one_of_lt hj9, hg9 j hj9 x hx]
    simp
  · have hnot := notMem_coreHitEvent_of_lastHitDate_lt (z := z) hbj hjt
    obtain ⟨h0, h1, h2⟩ := hgbd j (by omega) hjt hnot x hx
    have hZ : lastHitZ p kit run j z ω' = ENNReal.ofReal ((2 * p.K.cShell) ^ contactCores p kit run j z ω') := by
      classical
      unfold lastHitZ
      simp only [hnot, ↓reduceIte]
    refine ⟨h0, ?_, ?_⟩
    · rw [hZ]; exact ENNReal.ofReal_le_ofReal h1
    · rw [hZ]; exact ENNReal.ofReal_le_ofReal h2

/-- (Section 14) `densityMomentAt ≤ E[2 M^Υ]` with `M = sup_{closure(z + □₀)} (ρ ∨ ρ⁻¹)`. -/
theorem densityMomentAt_le_lintegral_two_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → PDE.Vec d → ℝ) (Υ : ℕ) (z : Fin d → ℤ) (hρ : ∀ ω x, 0 < ρ ω x) :
    densityMomentAt P ρ Υ z ≤
      ∫⁻ ω, 2 * Moments1.sup_osc (closure (cube (latticePoint z) 1)) (ρ ω) ^ (Υ : ℝ) ∂P := by
  unfold densityMomentAt
  refine lintegral_mono fun ω => ?_
  set M := Moments1.sup_osc (closure (cube (latticePoint z) 1)) (ρ ω) with hM
  have hle : ∀ x ∈ cube (latticePoint z) 1, ENNReal.ofReal (max (ρ ω x) (ρ ω x)⁻¹) ≤ M := by
    intro x hx
    exact le_iSup₂ (f := fun y _ => ENNReal.ofReal (max (ρ ω y) (ρ ω y)⁻¹)) x (subset_closure hx)
  have h1 : (⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal (ρ ω x ^ Υ)) ≤ M ^ (Υ : ℝ) := by
    refine iSup₂_le fun x hx => ?_
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hρ ω x).le]
    exact pow_le_pow_left' ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans (hle x hx)) Υ
  have h2 : (⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ)) ≤ M ^ (Υ : ℝ) := by
    refine iSup₂_le fun x hx => ?_
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (inv_pos.mpr (hρ ω x)).le]
    exact pow_le_pow_left' ((ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans (hle x hx)) Υ
  calc _ ≤ M ^ (Υ : ℝ) + M ^ (Υ : ℝ) := add_le_add h1 h2
    _ = _ := (two_mul _).symm

end IsotropicDrift.Construction

end
