/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.LpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mass functional on scalar (L^2)

The compact smooth Bogovskiĭ right inverse removes the mass
using its averaging density. This is a continuous linear correction
on any finite-volume solve domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Integration is a continuous linear functional on scalar (L^2)
over a set of finite measure. -/
noncomputable def scalarL2MassCLM {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ ⊤) :
    ScalarLp U 2 →L[ℝ] ℝ := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hU.lt_top⟩
  exact innerSL ℝ ((memLp_const (1 : ℝ) : MemLp (fun _ : Vec d => (1 : ℝ))
    2 (volumeOn U)).toLp _)

/-- The mass functional computes the integral of any (L^2) representative. -/
theorem scalarL2MassCLM_apply {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (F : ScalarLp U 2) :
    scalarL2MassCLM hU F = ∫ x in U, F x := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hU.lt_top⟩
  let h : MemLp (fun _ : Vec d => (1 : ℝ)) 2 (volumeOn U) := memLp_const _
  change inner ℝ (h.toLp _) F = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_one]

end IsotropicDrift.Foundations.Bogovskii
