/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.CollarData
public import IsotropicDrift.Foundations.SweepCore.ParentCurrent
public import IsotropicDrift.Foundations.SweepCore.NeumannResponse

/-!
# The one-ball current as a function of the data

The definitions implement the two alternatives in Section 8. The
star center set is intersected with the open solve ball, which changes
its density only on a null subset of the sphere.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham

variable {d : ℕ}

/-- The mean-zero scalar source for the solve ball, with the root
and attached alternatives of Section 8. -/
@[expose] noncomputable def sweepBallSource (U Ω Z : Set (Vec d)) (s : Vec d → ℝ) :
    Vec d → ℝ := by
  classical
  exact if Ω = ∅ then s else balanceSweepSource U Z ((U \ Ω).indicator s)

/-- The segment correction in Section 8, which is zero for a root. -/
@[expose] noncomputable def sweepParentResponse (U Ω Z : Set (Vec d)) (s : Vec d → ℝ) :
    Vec d → Vec d := by
  classical
  exact if Ω = ∅ then 0 else bogovskiiCurrent (sweepCenterDensity Z) (s - sweepBallSource U Ω Z s)

/-- The Neumann gradient of Section 8, extended by zero from the solve ball. -/
@[expose] noncomputable def sweepBallGradient (c : Vec d) (b R : ℝ) (Ω Z : Set (Vec d))
    (F : Vec d → Vec d) : Vec d → Vec d :=
  sweepNeumannResponse c R (sweepBallSource (euclideanBall c R) Ω Z
    (cutoffDivergence (sweepCollar c b R) F))

/-- The solenoidal current of Section 8 on the solve ball, extended by zero. -/
@[expose] noncomputable def sweepBallCurrent (c : Vec d) (b R : ℝ) (Ω Z : Set (Vec d))
    (F : Vec d → Vec d) : Vec d → Vec d :=
  let U := euclideanBall c R
  let η := sweepCollar c b R
  let s := cutoffDivergence η F
  U.indicator fun x => η x • F x + sweepBallGradient c b R Ω Z F x - sweepParentResponse U Ω Z s x

/-- The one-ball response is measurable for a measurable incoming field. -/
theorem measurable_sweepBallCurrent {c : Vec d} {b R : ℝ} (hb : 0 < b) (hR : b < R)
    {Ω Z : Set (Vec d)} (hΩ : MeasurableSet Ω) (hZ : MeasurableSet Z) {F : Vec d → Vec d}
    (hF : Measurable F) : Measurable (sweepBallCurrent c b R Ω Z F) := by
  classical
  let U := euclideanBall c R
  let η := sweepCollar c b R
  let s := cutoffDivergence η F
  have hη := (sweepCollar_spec c hb hR).1
  have hs : Measurable s := by
    unfold s cutoffDivergence
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hF).mul
        (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
  have hU := measurableSet_euclideanBall c R
  have hz : Measurable (sweepCenterDensity Z) := measurable_const.indicator hZ
  have hsource : Measurable (sweepBallSource U Ω Z s) := by
    unfold sweepBallSource
    split
    · exact hs
    · unfold balanceSweepSource
      exact (hs.indicator (hU.diff hΩ)).sub (measurable_const.mul hz)
  have hv : Measurable (sweepParentResponse U Ω Z s) := by
    unfold sweepParentResponse
    split
    · exact measurable_const
    · exact measurable_sweepSegmentCurrent hz (hs.sub hsource)
  have hw : Measurable (sweepBallGradient c b R Ω Z F) := measurable_sweepNeumannResponse ..
  exact (((hη.continuous.measurable.smul hF).add hw).sub hv).indicator hU

end IsotropicDrift.Foundations.SweepCore
