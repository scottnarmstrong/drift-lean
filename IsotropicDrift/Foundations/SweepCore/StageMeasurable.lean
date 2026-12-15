/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentStage

/-!
# Measurable vector representatives along the sweep

For fixed geometry, the canonical one-ball solve currents have
measurable representatives. Thus the iteration in Section 8 can
subtract the actual stage field without further choices.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n j : ℕ}

private theorem isOpen_higher_labels (Us : Set (Label d)) (j : ℕ) :
    IsOpen (higherUnion (nominalList Us) j) := by
  rw [higherUnion_nominalList]
  exact isOpen_sweep_ballsSet _

/-- Each correction in a finite generation sum is a measurable field
for a measurable incoming field. -/
theorem measurable_sweepStageCurrent (hd : 0 < d) {Us : Set (Label d)} {VA W : Set (Vec d)}
    (hb : ∀ β ∈ Us, 0 < β.radius) (hS : (sweepStageLabels n j Us VA W).Finite)
    {F : Vec d → Vec d} (hF : Measurable F) :
    Measurable (sweepStageCurrent n j Us VA W F) := by
  let S := sweepStageLabels n j Us VA W
  let : Fintype S := hS.fintype
  let A := higherUnion (nominalList Us) j
  have he : sweepStageCurrent n j Us VA W F =
      fun x => ∑ β : S, sweepLabelCurrent n β.1 A F x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  rw [he]
  refine Finset.measurable_fun_sum _ fun β _ => ?_
  let R := sweepRadius n β.1
  let U := euclideanBall β.1.center R
  let Ω := U ∩ A
  have hβ : β.1 ∈ Us := β.2.1
  obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd β.1 (hb β.1 hβ)
  have hR : β.1.radius < R :=
    sub_pos.mp ((div_pos (mul_pos hμ (hb β.1 hβ)) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
  have hU := measurableSet_euclideanBall β.1.center R
  have hΩ : MeasurableSet Ω := hU.inter (isOpen_higher_labels Us j).measurableSet
  exact measurable_sweepBallCurrent (hb β.1 hβ) hR hΩ
    ((isClosed_sweepCenters Ω).measurableSet.inter hU) hF

end IsotropicDrift.Foundations.SweepCore
