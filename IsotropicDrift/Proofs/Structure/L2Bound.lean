/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Structure.NegGlobal
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube

/-!
# The `L̲²` bound on the triadic cube (Section 3, Section 15)

If `⨍_Q ρ² ≤ 9` on the cubes `Q` of a tiling of `□_m` by cubes of side `3^l`, then
`‖ρ‖_{L̲²(□_m)} ≤ 3`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

open IsotropicDrift.DriftLimit

variable {d : ℕ}

private theorem tile_center_eq' (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    latticePoint (tileCenter (0 : Fin d → ℤ) l q j) =
      (3 : ℝ) ^ l • latticePoint (fun i => ((j i : ℕ) : ℤ) - q) := by
  funext i
  simp only [latticePoint, tileCenter, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  ring

/-- `triadicCube d m` is the union of the `(2q+1)^d` tiles of side `3^l`, `l ≤ m`. -/
theorem exists_tiling (m l : ℕ) (hl : l ≤ m) : ∃ q : ℕ,
    triadicCube d m = cube (latticePoint (0 : Fin d → ℤ)) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * q + 1 = 3 ^ (m - l) := by
    obtain ⟨k, hk⟩ := (Odd.pow (by decide : Odd 3) : Odd (3 ^ (m - l)))
    exact ⟨k, hk.symm⟩
  refine ⟨q, ?_⟩
  have hR : (3 : ℝ) ^ m = ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := by
    rw [hq]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [← hR, triadicCube]
  congr 1
  funext i
  simp [latticePoint]

/-- `‖ρ‖_{L̲²(□_m)} ≤ 3` from the second-moment bounds on the tiles. -/
theorem avgLpNorm_two_le (m l : ℕ) (hl : l ≤ m) {ρ : PDE.Vec d → ℝ} (hρc : Continuous ρ)
    (htile : ∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l) ⊆ triadicCube d m →
      (⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x ^ 2) ≤ 9) :
    avgLpNorm 2 (triadicCube d m) ρ ≤ 3 := by
  obtain ⟨q, hU⟩ := exists_tiling (d := d) m l hl
  have hRq : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := by positivity
  rw [hU] at htile ⊢
  set Rq : ℝ := ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l with hRqdef
  let Qt : (Fin d → Fin (2 * q + 1)) → Set (PDE.Vec d) := fun j =>
    cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l)
  have hQm : ∀ j, MeasurableSet (Qt j) := fun j =>
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hsub : ⋃ j, Qt j ⊆ cube (latticePoint (0 : Fin d → ℤ)) Rq :=
    iUnion_subset fun j => tile_subset l q j
  have hvpos : 0 < volume (cube (latticePoint (0 : Fin d → ℤ)) Rq) :=
    Foundations.PoincareForms.volume_cube_pos _ hRq
  have hvtop : volume (cube (latticePoint (0 : Fin d → ℤ)) Rq) < ⊤ :=
    Foundations.PoincareForms.volume_cube_lt_top _ hRq
  have htileL : ∀ j, ∫⁻ x in Qt j, ‖ρ x‖ₑ ^ (2 : ℝ) ≤ 9 * volume (Qt j) := by
    intro j
    have hQpos : 0 < volume (Qt j) := Foundations.PoincareForms.volume_cube_pos _ (by positivity)
    have hQfin : volume (Qt j) < ⊤ := Foundations.PoincareForms.volume_cube_lt_top _ (by positivity)
    have hint : IntegrableOn (fun x => ρ x ^ 2) (Qt j) := by
      have hcl : IsCompact (closure (Qt j)) := by
        rw [show Qt j = cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l) from rfl,
          Foundations.PoincareForms.cube_eq_metric_ball _ (by positivity)]
        exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
          (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      exact ((hρc.pow 2).continuousOn.integrableOn_compact hcl).mono_set subset_closure
    have hQeq : Qt j = cube ((3 : ℝ) ^ l • latticePoint (fun i => ((j i : ℕ) : ℤ) - q))
        ((3 : ℝ) ^ l) := by
      change cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l) = _
      rw [tile_center_eq']
    have hz := htile (fun i => ((j i : ℕ) : ℤ) - q) (by rw [← hQeq]; exact tile_subset l q j)
    rw [← hQeq, setAverage_eq, smul_eq_mul] at hz
    have hQr : 0 < volume.real (Qt j) := ENNReal.toReal_pos hQpos.ne' hQfin.ne
    have hz' : ∫ x in Qt j, ρ x ^ 2 ≤ 9 * volume.real (Qt j) := by
      have h9 := mul_le_mul_of_nonneg_left hz hQr.le
      rw [← mul_assoc, mul_inv_cancel₀ hQr.ne', one_mul] at h9
      linarith only [h9]
    have hconv : ∫⁻ x in Qt j, ‖ρ x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in Qt j, ρ x ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      congr 1
      rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hconv]
    calc ENNReal.ofReal (∫ x in Qt j, ρ x ^ 2) ≤ ENNReal.ofReal (9 * volume.real (Qt j)) :=
          ENNReal.ofReal_le_ofReal hz'
      _ = 9 * volume (Qt j) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp only [Measure.real, ENNReal.ofReal_toReal hQfin.ne, ENNReal.ofReal_ofNat]
  have hmain : ∫⁻ x in cube (latticePoint (0 : Fin d → ℤ)) Rq, ‖ρ x‖ₑ ^ (2 : ℝ) ≤
      9 * volume (cube (latticePoint (0 : Fin d → ℤ)) Rq) := by
    calc ∫⁻ x in cube (latticePoint (0 : Fin d → ℤ)) Rq, ‖ρ x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in ⋃ j, Qt j, ‖ρ x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set' (cube_ae_le_tiles (0 : Fin d → ℤ) l q)
      _ ≤ ∑' j, ∫⁻ x in Qt j, ‖ρ x‖ₑ ^ (2 : ℝ) := lintegral_iUnion_le _ _
      _ = ∑ j, ∫⁻ x in Qt j, ‖ρ x‖ₑ ^ (2 : ℝ) := tsum_fintype _
      _ ≤ ∑ j, 9 * volume (Qt j) := Finset.sum_le_sum fun j _ => htileL j
      _ = 9 * ∑ j, volume (Qt j) := (Finset.mul_sum _ _ _).symm
      _ = 9 * volume (⋃ j, Qt j) := by
          rw [measure_iUnion (tile_disjoint l q) hQm, tsum_fintype]
      _ ≤ 9 * volume (cube (latticePoint (0 : Fin d → ℤ)) Rq) := by
          gcongr
  unfold avgLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (hρc.aestronglyMeasurable)]
  simp only [ENNReal.toReal_ofNat, lintegral_smul_measure]
  have h9 : (9 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ≥0∞) = 3 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]
    norm_num
  calc _ ≤ ((volume (cube (latticePoint (0 : Fin d → ℤ)) Rq))⁻¹ *
        (9 * volume (cube (latticePoint (0 : Fin d → ℤ)) Rq))) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [smul_eq_mul]
        gcongr
    _ = (9 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
        rw [mul_comm 9, ← mul_assoc, ENNReal.inv_mul_cancel hvpos.ne' hvtop.ne, one_mul]
    _ = 3 := h9

end IsotropicDrift.Construction.StructureInternal

end
