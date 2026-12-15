/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Graph

/-!
# The scalar mass functional at general exponent

Integration is a Hölder pairing against the constant one
on a finite-volume solve domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Integration defines a continuous linear map on scalar (L^p) for
every exponent at least one on finite-volume domains. -/
noncomputable def scalarLpMassCLM {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ScalarLp U p →L[ℝ] ℝ := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hU.lt_top⟩
  exact (scalarLpDualPairing U p).flip ((memLp_const (1 : ℝ) :
    MemLp (fun _ : Vec d => (1 : ℝ)) p.conjExponent (volumeOn U)).toLp _)

/-- Evaluate the mass functional on a representative of a scalar
Lebesgue class. -/
theorem scalarLpMassCLM_apply {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ScalarLp U p) :
    scalarLpMassCLM hU p f = ∫ x in U, f x := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hU.lt_top⟩
  let h : MemLp (fun _ : Vec d => (1 : ℝ)) p.conjExponent (volumeOn U) := memLp_const _
  change scalarLpDualPairing U p f (h.toLp _) = _
  rw [scalarLpDualPairing_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, mul_one]

end IsotropicDrift.Foundations.Bogovskii
