/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# Volumes of balls by scaling

`|B_t(x)| = t^d |B_1|`; the harmonic approximation converts normalized to unnormalized
norms on balls of comparable radius with this formula.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The volume of the unit ball. -/
noncomputable def unitBallVol (d : ℕ) : ℝ := (volume (eBall (0 : PDE.Vec d) 1)).toReal

theorem unitBallVol_pos : 0 < unitBallVol d :=
  ENNReal.toReal_pos (volume_eBall_pos (0 : PDE.Vec d) one_pos) (volume_eBall_ne_top _ _)

theorem volume_eBall_toReal (x : PDE.Vec d) {t : ℝ} (ht : 0 < t) :
    (volume (eBall x t)).toReal = t ^ d * unitBallVol d := by
  rw [volume_eBall_scale (0 : PDE.Vec d) x one_pos ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), div_one]
  rfl

theorem volume_eBall_toReal_pos (x : PDE.Vec d) {t : ℝ} (ht : 0 < t) :
    0 < (volume (eBall x t)).toReal := by
  rw [volume_eBall_toReal x ht]
  exact mul_pos (pow_pos ht _) unitBallVol_pos

theorem volume_eBall_lt_top (x : PDE.Vec d) (t : ℝ) : volume (eBall x t) < ⊤ :=
  (volume_eBall_ne_top x t).lt_top

end IsotropicDrift.Construction

end
