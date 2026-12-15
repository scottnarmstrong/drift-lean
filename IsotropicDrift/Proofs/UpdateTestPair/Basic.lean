/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Hierarchy.Volume
public import PDEFoundation.Sobolev.H1.Pairing

/-!
# Small helpers for the test-pair files (Section 11)

Balls are open and increasing in the radius, have finite volume, and `L^a` on a ball with
`2 ≤ a` is `L²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem testPair_isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem testPair_eBall_mono (x : Vec d) {r s : ℝ} (h : r ≤ s) : eBall x r ⊆ eBall x s :=
  fun y hy => (show vecEuclideanNorm (y - x) < r from hy).trans_le h

theorem testPair_finite_restrict_eBall (x : Vec d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (eBall x r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x r).lt_top⟩

theorem testPair_memVectorL2_of_memLp {x : Vec d} {r : ℝ} {a : ℝ≥0∞} {f : Vec d → Vec d}
    (ha : 2 ≤ a) (hf : VecMemLp a (eBall x r) f) : MemVectorL2On (eBall x r) f := by
  have := testPair_finite_restrict_eBall x r
  exact fun j => (hf j).mono_exponent ha

theorem testPair_isBounded_eBall (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) := by
  refine (isCompact_euclideanClosedBall x (le_max_right r 0)).isBounded.subset fun y hy => ?_
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (le_max_right r 0)]
  exact (le_of_lt (show vecEuclideanNorm (y - x) < r from hy)).trans (le_max_left r 0)

theorem testPair_conjExp_le_two (hd : 3 ≤ d) : conjExp (4 * (d : ℝ)) ≤ 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [conjExp, ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by linarith only [hd'] : (0 : ℝ) < 4 * d - 1)]
  linarith only [hd']

end IsotropicDrift.Construction

end
