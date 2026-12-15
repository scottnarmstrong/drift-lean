/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
import IsotropicDrift.Foundations.DriftLimit.Convergence

/-! # Provider for the existence and uniqueness of the drift limit -/

public section

open MeasureTheory

universe u

namespace IsotropicDrift.Provider

/-- The drift series has an almost-sure local limit, unique up to almost-everywhere equality. -/
theorem exists_driftLimit (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1 < α) (hαd : α ≤ d / 2)
    (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs) :
    (∃ b : Ω → PDE.Vec d → PDE.Vec d, IsDriftLimit P bs b) ∧
      ∀ b b' : Ω → PDE.Vec d → PDE.Vec d, IsDriftLimit P bs b → IsDriftLimit P bs b' →
        ∀ᵐ ω ∂P, b ω =ᵐ[volume] b' ω := by
  -- Retain the source normalization in the statement. Convergence uses `1 < α`.
  have _ := hαd
  have hd₀ : 0 < d := by omega
  exact ⟨⟨fun ω x => ∑' l, increment bs l ω x,
      DriftLimit.isDriftLimit_tsum hd₀ henv hscale (mul_nonneg hη.le hlam.le) hα⟩,
    fun _ _ hb hb' => DriftLimit.ae_eq_of_isDriftLimit hd₀ henv hb hb'⟩

end IsotropicDrift.Provider
