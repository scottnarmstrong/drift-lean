/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-!
# Algebra of the compact error

The pointwise calculation in Section 11. The exact support of
the original data makes the cutoff equal one wherever it affects that data.
-/

public section

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {ι : Type*}

/-- The algebra of `e.patch.err` (Section 11) after the weak
product rule for `w` and the divergence identity for `P`. -/
theorem patch_error_identity (I I₀ : Finset ι) (c : Mat d) (t dF : ℝ)
    (Dv DdF Dχ F ξ : Vec d) (Dω a : ι → Vec d) (χroot dbar : ι → ℝ)
    (hdata : t ≠ 1 → Dv = 0 ∧ F = 0 ∧ ξ = 0) :
    let Dw := Dv + t • DdF + dF • Dχ -
      ∑ i ∈ I, (χroot i * (dF - dbar i)) • Dω i
    let J := t • (matTVec c (DdF + Dv) + F + ξ) - ∑ j ∈ I₀, a j
    let E := dF • matTVec c Dχ -
      (∑ i ∈ I, (χroot i * (dF - dbar i)) • matTVec c (Dω i)) + ∑ j ∈ I₀, a j
    matTVec c Dw - J = -F - ξ + E := by
  let L : Vec d →ₗ[ℝ] Vec d := c.transpose.mulVecLin
  have ht : t • (L Dv + F + ξ) = L Dv + F + ξ := by
    by_cases h : t = 1
    · rw [h, one_smul]
    · obtain ⟨hv, hF, hξ⟩ := hdata h
      rw [hv, hF, hξ, map_zero, add_zero, add_zero, smul_zero]
  have hsplit : t • (L (DdF + Dv) + F + ξ) = t • L DdF + (L Dv + F + ξ) := by
    rw [map_add, show L DdF + L Dv + F + ξ = L DdF + (L Dv + F + ξ) by abel, smul_add, ht]
  change L (Dv + t • DdF + dF • Dχ - ∑ i ∈ I, (χroot i * (dF - dbar i)) • Dω i) -
      (t • (L (DdF + Dv) + F + ξ) - ∑ j ∈ I₀, a j) =
    -F - ξ + (dF • L Dχ - (∑ i ∈ I, (χroot i * (dF - dbar i)) • L (Dω i)) + ∑ j ∈ I₀, a j)
  rw [hsplit]
  simp only [map_sub, map_add, map_smul, map_sum]
  abel

end IsotropicDrift.Foundations.PatchCore
