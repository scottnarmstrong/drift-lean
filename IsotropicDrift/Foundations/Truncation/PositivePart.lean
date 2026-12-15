/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10Truncation

/-!
# Zero trace of higher positive parts

The boundary condition in part (i) is imposed at the level M. The
positive part above every higher level has zero trace as well.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- The positive part above a constant level, as a Sobolev function. -/
@[expose] noncomputable def positivePart {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ∞) (u : H1Function U) (t : ℝ) :
    H1Function U := positivePartOpen hU u t (memL2On_positivePart_of_finite u hfin t)

private theorem max_sub_sub_max (x M t : ℝ) (ht : M ≤ t) :
    max (max (x - M) 0 - (t - M)) 0 = max (x - t) 0 := by
  by_cases hx : M ≤ x
  · rw [max_eq_left (sub_nonneg.mpr hx)]
    congr 1
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)),
      max_eq_right (by linarith only [ht]), max_eq_right (by linarith only [hx, ht])]

/-- A level increase preserves the zero-trace condition for positive parts. -/
theorem memH10_positivePart_of_le {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ∞) (u : H1Function U) {M t : ℝ}
    (hM : MemH10 U (fun x => max (u x - M) 0)) (ht : M ≤ t) :
    MemH10 U (positivePart hU hfin u t).toFun := by
  let z := ofMemH10 hU (positivePart hU hfin u M) hM
  have h := memH10_positivePart hU hfin z (sub_nonneg.mpr ht)
  have he : (positivePartOpen hU z.toH1Function (t - M)
      (memL2On_positivePart_of_nonneg z.toH1Function (sub_nonneg.mpr ht))).toFun =
      (positivePart hU hfin u t).toFun := by
    funext x
    exact max_sub_sub_max (u x) M t ht
  exact he ▸ h

end IsotropicDrift.Foundations.Truncation
