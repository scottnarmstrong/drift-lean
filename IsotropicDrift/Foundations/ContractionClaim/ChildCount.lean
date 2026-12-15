/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume
import Mathlib.Tactic.Linarith

/-! # The number of central children

The paper, Section 10. The inner quarter
ball is covered, up to a null set, by the children lying in the half ball.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

private theorem ball_subset_parent {d : ℕ} (w : Vec d) {ℓ t : ℝ}
    (hℓ : 0 < ℓ) (ht : 0 < t) (htℓ : t ≤ ℓ / 2) :
    euclideanBall w t ⊆ cube w ℓ := by
  rw [cube_eq_metric_ball w hℓ]
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt
    (((mem_euclideanBall_iff_vecEuclideanNorm_lt ht).1 hx).trans_le htℓ)

/-- The children contained in the half ball in the paper occupy a common
dimensional fraction of the volume of the parent. -/
theorem exists_child_volume_fraction (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type*} [Fintype ι] (w : Vec d) (z : ι → Vec d) {ℓ R : ℝ},
    0 < R → 0 < ℓ → 64 * Real.sqrt d * R ≤ ℓ →
    volume (cube w ℓ \ ⋃ i, cube (z i) R) = 0 →
    ∃ I : Finset ι, (∀ i, i ∈ I ↔ cube (z i) R ⊆ euclideanBall w (ℓ / 32)) ∧
      c * ℓ ^ d ≤ (I.card : ℝ) * R ^ d := by
  classical
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hV : 0 < V := volume_euclideanBall_toReal_pos _ one_pos
  refine ⟨V / 64 ^ d, by positivity, ?_⟩
  intro ι _ w z ℓ R hR hℓ hD hcover
  let I := Finset.univ.filter fun i => cube (z i) R ⊆ euclideanBall w (ℓ / 32)
  have hI (i : ι) : i ∈ I ↔ cube (z i) R ⊆ euclideanBall w (ℓ / 32) :=
    Finset.mem_filter_univ _
  refine ⟨I, hI, ?_⟩
  let B := euclideanBall w (ℓ / 64)
  have hBpos : 0 < ℓ / 64 := by positivity
  have hBW : B ⊆ cube w ℓ := ball_subset_parent w hℓ hBpos (by linarith only [hℓ])
  have hsmall {i : ι} {x : Vec d} (hx : x ∈ B) (hi : x ∈ cube (z i) R) : i ∈ I := by
    refine (hI i).2 fun y hy => ?_
    have hxy := hasEuclideanDiameterLE_cube (z i) hR hy hi
    have hxw := (mem_euclideanBall_iff_vecEuclideanNorm_lt hBpos).1 hx
    have ht := vecEuclideanNorm_add_le (y - x) (x - w)
    rw [sub_add_sub_cancel] at ht
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < ℓ / 32)).2
      (by linarith only [hD, ht, hxy, hxw])
  have hA : ∀ᵐ x ∂volume, x ∉ (cube w ℓ \ ⋃ i, cube (z i) R) :=
    ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hcover)
  have hU : B ≤ᵐ[(volume : Measure (Vec d))] ⋃ i ∈ I, cube (z i) R := by
    filter_upwards [hA] with x hx hxB
    have hxu : x ∈ ⋃ i, cube (z i) R := by
      by_contra hn
      exact hx ⟨hBW hxB, hn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxu
    exact mem_iUnion₂.2 ⟨i, hsmall hxB hi, hi⟩
  have h := (measure_mono_ae hU).trans (measure_biUnion_finset_le I (fun i => cube (z i) R))
  simp only [volume_cube _ hR, Finset.sum_const, nsmul_eq_mul] at h
  have hval := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    volume_euclideanBall_toReal_eq_unit_mul_of_pos w hBpos, div_pow] at hval
  change V / 64 ^ d * ℓ ^ d ≤ _
  exact le_trans (le_of_eq (by ring)) hval

end IsotropicDrift.Foundations.ContractionClaim

end
