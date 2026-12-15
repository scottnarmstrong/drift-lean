/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.WeakDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak gradients on `ℝ^d` are unique almost everywhere

Two bounded weak gradients of one function on `ℝ^d` agree almost everywhere (fundamental lemma of the
calculus of variations). Used to identify the witness `w.dzeta` with the cutoff gradient (Section 13).
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two `L^∞` weak gradients of the same function on `ℝ^d` agree a.e. -/
theorem hasWeakGradient_ae_unique {u : Vec d → ℝ} {D D' : Vec d → Vec d}
    (hD : VecMemLp ⊤ Set.univ D) (hD' : VecMemLp ⊤ Set.univ D')
    (h : HasWeakGradientOn Set.univ u D) (h' : HasWeakGradientOn Set.univ u D') :
    ∀ᵐ x ∂(volume : Measure (Vec d)), D x = D' x := by
  have hi : ∀ i, ∀ᵐ x ∂(volume : Measure (Vec d)), D x i = D' x i := by
    intro i
    have h1 : LocallyIntegrable (fun x => D x i) volume := by
      have := hD i
      rw [Measure.restrict_univ] at this
      exact this.locallyIntegrable le_top
    have h2 : LocallyIntegrable (fun x => D' x i) volume := by
      have := hD' i
      rw [Measure.restrict_univ] at this
      exact this.locallyIntegrable le_top
    refine ae_eq_of_integral_contDiff_smul_eq h1 h2 fun g hg hgc => ?_
    have e1 := h i g hg hgc (subset_univ _)
    have e2 := h' i g hg hgc (subset_univ _)
    rw [Measure.restrict_univ] at e1 e2
    simp only [smul_eq_mul]
    have : ∫ x, D x i * g x = ∫ x, D' x i * g x := by linarith only [e1, e2]
    simpa only [mul_comm] using this
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

end IsotropicDrift.Construction

end
