/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.Local
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# The installation cutoff as a local Sobolev function (Section 13)

`ζ_γ` is continuous, and a bounded weak gradient makes it a `W^{1,2d}_loc` function on every
open set.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

private theorem continuous_quotientDistBalls' (F : Set (Vec d × ℝ)) (z : Vec d) :
    Continuous (fun x => quotientDistBalls F x z) := by
  classical
  have hle (x y : Vec d) : quotientDistBalls F x z ≤
      vecEuclideanNorm (x - y) + quotientDistBalls F y z := by
    apply (quotientDistBalls_le_prefix F x y z).trans
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact add_le_add_left (vecEuclideanNorm_nonneg _) _
    · exact le_rfl
  have hLip : Ch4Infra.EucLip 1 (fun x => quotientDistBalls F x z) := by
    intro x y
    rw [one_mul, abs_le]
    have hxy := hle x y
    have hyx := hle y x
    rw [vecEuclideanNorm_sub_comm y x] at hyx
    constructor <;> linarith only [hxy, hyx]
  exact hLip.continuous zero_le_one

/-- The cutoff `ζ_γ` is continuous. -/
theorem RepairCtx.continuous_zeta (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) :
    Continuous (c.zeta n γ) := by
  unfold RepairCtx.zeta distN quotientDist
  exact continuous_const.min
    (((continuous_const.sub (continuous_quotientDistBalls' _ _)).max continuous_const).div_const _)

/-- `ζ_γ ∈ W^{1,2d}_loc(V)` with the gradient `Dζ` of an installation witness. -/
theorem RepairCtx.locSob_zeta (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) {V : Set (Vec d)} (hV : IsOpen V)
    {Dζ : Vec d → Vec d} (hb : VecMemLp ⊤ Set.univ Dζ)
    (hw : HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) : LocSob V (c.zeta n γ) Dζ := by
  refine LocSob.of_continuous (c.continuous_zeta n γ) (hw.restrict hV (subset_univ V)) ?_
  intro K hK _ i
  have hf : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h := hb i
  rw [Measure.restrict_univ] at h
  exact (h.mono_measure Measure.restrict_le_self).mono_exponent le_top

end IsotropicDrift.Construction

end
