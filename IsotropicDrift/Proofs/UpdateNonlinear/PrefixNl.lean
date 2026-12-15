/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
public import IsotropicDrift.Proofs.UpdateNonlinear.PassNumeric
import IsotropicDrift.Proofs.UpdateNonlinear.VolumeConv

/-!
# The eventual prefix for the passing-hole absorption

`BAt.pass_numeric`: the inequality of `PassNumeric` for every stage `n`, eventually in the base exponent,
with the depth constant `E.cDepth` and the floor constant `C` fixed beforehand.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem BAt.pass_numeric (hd : 3 ≤ d) (C : ℝ) :
    BAt d fun K E α S _ => ∀ n : ℕ,
      (2 + (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2)) *
        (2 * E.cDepth * ((MeasureTheory.volume (eBall (0 : PDE.Vec d) 1)).toReal) ^
          (1 / (2 * (d : ℝ)))) * S.r n ^ (-(1.9 * K.tau α)) * S.eps n ≤
        S.r n ^ (-K.tau α) * Mraw S n ∧ S.r n ^ (-K.tau α) * Mraw S n < 1 := by
  unfold BAt EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  have hc : 0 ≤ 2 * E.cDepth * ((MeasureTheory.volume (eBall (0 : PDE.Vec d) 1)).toReal) ^
      (1 / (2 * (d : ℝ))) := by
    have := E.one_le_cDepth
    have h2 : 0 ≤ ((MeasureTheory.volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    positivity
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_pass_numeric K hd hα hc C
  filter_upwards [eventually_ge_atTop M] with m hm
  exact Eventually.of_forall fun η S hS => hM S (hS ▸ hm)

end IsotropicDrift.Construction

end
