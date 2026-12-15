/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Rellich.Hilbert

/-!
# Hölder exponents for the drift term

The exponents `2d`, `2d/(d-1)` and `2d/(d+1)` of the proof of Lemma `l.rough`(i).
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift

/-- The integrability exponent of the drift. -/
@[expose] noncomputable def driftExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (d : ℝ))

/-- The subcritical exponent of the value in the drift pairing. -/
@[expose] noncomputable def testExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 1))

/-- The integrability exponent of the drift contracted with an energy gradient. -/
noncomputable abbrev productExponent (d : ℕ) : ℝ≥0∞ :=
  (testExponent d).conjExponent

variable {d : ℕ}

/-- The test exponent is a Banach-space exponent. -/
theorem fact_testExponent (hd : 3 ≤ d) : Fact (1 ≤ testExponent d) :=
  ⟨(Rellich.drift_exponent_bounds hd).1⟩

/-- The test exponent lies strictly below the critical Sobolev exponent. -/
theorem testExponent_lt_twoStar (hd : 3 ≤ d) : testExponent d < sobolevTwoStar d :=
  (Rellich.drift_exponent_bounds hd).2

/-- The conjugate drift exponent is a Banach-space exponent. -/
theorem fact_productExponent (hd : 3 ≤ d) : Fact (1 ≤ productExponent d) := by
  have : ENNReal.HolderConjugate (testExponent d) (productExponent d) :=
    ENNReal.HolderConjugate.conjExponent (fact_testExponent hd).out
  exact ⟨ENNReal.HolderTriple.le (productExponent d) (testExponent d) 1⟩

private theorem real_dimension (hd : 3 ≤ d) : (3 : ℝ) ≤ d := by exact_mod_cast hd

private theorem inv_testExponent (hd : 3 ≤ d) :
    (testExponent d)⁻¹ = ENNReal.ofReal (((d : ℝ) - 1) / (2 * d)) := by
  have h := real_dimension hd
  rw [testExponent, ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div]

/-- The drift and the test value multiply into vector or scalar `L²`. -/
theorem holderTriple_drift_test (hd : 3 ≤ d) :
    ENNReal.HolderTriple (driftExponent d) (testExponent d) 2 := by
  have h := real_dimension hd
  constructor
  rw [inv_testExponent hd, driftExponent, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_add (inv_nonneg.mpr (by linarith))
      (div_nonneg (by linarith) (by linarith))]
  have hn : 2 * (d : ℝ) ≠ 0 := by linarith
  have he : (2 * (d : ℝ))⁻¹ + ((d : ℝ) - 1) / (2 * d) = 2⁻¹ := by
    field_simp
    ring
  rw [he, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem inv_productExponent (hd : 3 ≤ d) :
    (productExponent d)⁻¹ = ENNReal.ofReal (((d : ℝ) + 1) / (2 * d)) := by
  have h := real_dimension hd
  have hconj := (ENNReal.holderConjugate_iff.mp
    (ENNReal.HolderConjugate.conjExponent (fact_testExponent hd).out))
  change (testExponent d)⁻¹ + (productExponent d)⁻¹ = 1 at hconj
  rw [inv_testExponent hd] at hconj
  apply (ENNReal.add_right_inj (a := ENNReal.ofReal (((d : ℝ) - 1) / (2 * d)))
    ENNReal.ofReal_ne_top).mp
  rw [hconj, ← ENNReal.ofReal_add (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith))]
  have hn : 2 * (d : ℝ) ≠ 0 := by linarith
  have hr : ((d : ℝ) - 1) / (2 * d) + ((d : ℝ) + 1) / (2 * d) = 1 := by
    field_simp
    ring
  rw [hr, ENNReal.ofReal_one]

/-- The drift and the energy gradient multiply into the conjugate of the test space. -/
theorem holderTriple_drift_two (hd : 3 ≤ d) :
    ENNReal.HolderTriple (driftExponent d) 2 (productExponent d) := by
  have h := real_dimension hd
  constructor
  rw [inv_productExponent hd, driftExponent, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← (show ENNReal.ofReal 2 = 2 by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_add (inv_nonneg.mpr (by linarith)) (by norm_num)]
  congr 1
  have hn : 2 * (d : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- The drift-gradient product exponent is the advertised `2d / (d+1)`. -/
theorem productExponent_eq (hd : 3 ≤ d) :
    productExponent d = ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) + 1)) := by
  have h := real_dimension hd
  rw [← inv_inj, inv_productExponent hd,
    ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div]

end IsotropicDrift.Foundations.RoughDrift
