/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Measure.BallVolume

/-!
# Volume of a subset of the root ball

The estimate `|D| ≤ C R^d` used with the energy bound at Section 11 for `D ⊆ B_{1.01R}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PoincareForms

variable {d : ℕ}

private theorem patch_eBall_volume_toReal (x : Vec d) {r : ℝ} (hr : 0 < r) :
    (volume (eBall x r)).toReal = (volume (euclideanBall (0 : Vec d) 1)).toReal * r ^ d := by
  have he : eBall x r = euclideanBall x r :=
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  rw [he, ← mul_comm, ← volume_euclideanBall_toReal_eq_unit_mul_of_pos x hr]

/-- A subset of `B_{1.01R}(x)` has volume to the power `(d-1)/(2d)` at most a dimensional
constant times `R^{(d-1)/2}`. -/
theorem patch_volume_rpow_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R → ∀ Z : Set (Vec d),
      Z ⊆ eBall x (1.01 * R) →
      (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d)) ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  let W := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hW : 0 < W := volume_euclideanBall_toReal_pos _ zero_lt_one
  let e : ℝ := ((d : ℝ) - 1) / (2 * d)
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he : 0 ≤ e := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    dsimp only [e]; apply div_nonneg <;> linarith only [this]
  refine ⟨(W * (1.01 : ℝ) ^ d) ^ e, Real.rpow_pos_of_pos (mul_pos hW (by positivity)) _, ?_⟩
  intro x R hR Z hZ
  have hR' : 0 < 1.01 * R := by positivity
  have hfin : volume (eBall x (1.01 * R)) ≠ ⊤ := by
    have := volume_euclideanBall_ne_top x hR'.le
    rwa [← show eBall x (1.01 * R) = euclideanBall x (1.01 * R) from
      Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR').symm] at this
  have h1 : (volume Z).toReal ≤ W * (1.01 : ℝ) ^ d * R ^ d := by
    calc (volume Z).toReal ≤ (volume (eBall x (1.01 * R))).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hZ)
      _ = _ := by rw [patch_eBall_volume_toReal x hR', mul_pow]; ring
  calc (volume Z).toReal ^ e ≤ (W * (1.01 : ℝ) ^ d * R ^ d) ^ e :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg h1 he
    _ = (W * (1.01 : ℝ) ^ d) ^ e * R ^ (((d : ℝ) - 1) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R d,
          ← Real.rpow_mul hR.le]
        congr 2
        dsimp only [e]
        field_simp

end IsotropicDrift.Foundations.PatchCore
