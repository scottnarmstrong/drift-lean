/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.AvgNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateCompetitor.Cells

/-!
# The integral of `t_W²` on a cell (Section 11)

`t_W = (u_{W,p_W} - p_W · y) + B_{p_W}`.  By `e.upd.H`, `‖u - p·y‖_{L̲²(W')} ≤ a` on `W' ⊇ Q`, and
`|B_{p_W}| ≤ β` on `Q`; then `∫_Q t_W² ≤ 2 |W'| a² + 2 |Q| β²`.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- `∫_Q (w + B)² ≤ 2 |W'| a² + 2 |Q| β²` for `w` of normalized `L²(W')`-norm at most `a`, `Q ⊆ W'`
and `|B| ≤ β` on `Q`. -/
theorem sq_integral_sum_le {Q W : Set (Vec d)} (hQW : Q ⊆ W) (hQm : MeasurableSet Q)
    (hW0 : volume W ≠ 0) (hWt : volume W ≠ ⊤) {w B : Vec d → ℝ} {a β : ℝ} (ha : 0 ≤ a)
    (hw : avgLpNorm 2 W w ≤ ENNReal.ofReal a)
    (hBm : AEStronglyMeasurable B (volume.restrict Q)) (hB : ∀ y ∈ Q, |B y| ≤ β) :
    Integrable (fun y => (w y + B y) ^ 2) (volume.restrict Q) ∧
      ∫ y in Q, (w y + B y) ^ 2 ≤ 2 * ((volume W).toReal * a ^ 2) +
        2 * ((volume Q).toReal * β ^ 2) := by
  obtain ⟨hwi, hwint⟩ := sq_integral_le_of_avg hW0 hWt ha hw
  have hwiQ : Integrable (fun y => w y ^ 2) (volume.restrict Q) :=
    hwi.mono_measure (Measure.restrict_mono hQW le_rfl)
  have hQt : volume Q ≠ ⊤ := ne_top_of_le_ne_top hWt (measure_mono hQW)
  have hfinQ : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQt
  have hwm : AEStronglyMeasurable w (volume.restrict Q) := by
    have hlt : eLpNorm w 2 (volume.restrict W) < ⊤ := by
      rw [eLpNorm_two_eq_avg hW0 hWt]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hWt)
        (lt_of_le_of_lt hw ENNReal.ofReal_lt_top)
    have hm : AEStronglyMeasurable w (volume.restrict W) :=
      aestronglyMeasurable_of_eLpNorm_ne_top hlt.ne
    exact hm.mono_measure (Measure.restrict_mono hQW le_rfl)
  have hB2i : Integrable (fun y => B y ^ 2) (volume.restrict Q) := by
    refine Integrable.mono' (integrable_const (β ^ 2)) (hBm.pow 2) ?_
    filter_upwards [ae_restrict_mem hQm] with y hy
    rw [Real.norm_eq_abs, abs_pow, sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y hy) 2 |>.trans_eq' (by rw [sq_abs])
  have hdom : ∀ y, (w y + B y) ^ 2 ≤ 2 * w y ^ 2 + 2 * B y ^ 2 := fun y => by
    nlinarith only [sq_nonneg (w y - B y)]
  have hdi : Integrable (fun y => 2 * w y ^ 2 + 2 * B y ^ 2) (volume.restrict Q) :=
    (hwiQ.const_mul 2).add (hB2i.const_mul 2)
  have hsi : Integrable (fun y => (w y + B y) ^ 2) (volume.restrict Q) := by
    refine Integrable.mono' hdi ((hwm.add hBm).pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom y
  refine ⟨hsi, ?_⟩
  refine (integral_mono hsi hdi hdom).trans ?_
  rw [integral_add (hwiQ.const_mul 2) (hB2i.const_mul 2), integral_const_mul, integral_const_mul]
  have h1 : ∫ y in Q, w y ^ 2 ≤ ∫ y in W, w y ^ 2 :=
    setIntegral_mono_set hwi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hQW)
  have h2 : ∫ y in Q, B y ^ 2 ≤ (volume Q).toReal * β ^ 2 := by
    calc ∫ y in Q, B y ^ 2 ≤ ∫ y in Q, β ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem hQm] with y hy
          rw [← sq_abs (B y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB y hy) 2
      _ = (volume Q).toReal * β ^ 2 := by
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  linarith only [h1, h2, hwint]

/-- **The cell bound** for `t_W = u - p · y + B`: `∫_{3W/2} t_W² ≤ 2 (7H/4)^d (κ' H |p|)² +
2 (3H/2)^d (3.2 b |p|)²`, from `e.upd.H` on `W' = 7W/4` and `|B| ≤ 3.2 b |p|`. -/
theorem cell_t_sq_bound (xc : Vec d) {H : ℝ} (hH : 0 < H) {u B : Vec d → ℝ} {q : Vec d}
    {κ' b : ℝ} (hκ : 0 ≤ κ')
    (hUm : AEStronglyMeasurable u (volume.restrict (cube xc (7 / 4 * H))))
    (hHc : avgLpNorm 2 (cube xc (7 / 4 * H)) (fun x => |u x - vecDot q x|) ≤
      ENNReal.ofReal (κ' * H * vecEuclideanNorm q))
    (hBp : ∀ y ∈ cube xc (1.5 * H), |B y| ≤ 3.2 * b * vecEuclideanNorm q)
    (hBm : AEStronglyMeasurable B (volume.restrict (cube xc (1.5 * H)))) :
    Integrable (fun y => (u y - vecDot q y + B y) ^ 2) (volume.restrict (cube xc (1.5 * H))) ∧
      ∫ y in cube xc (1.5 * H), (u y - vecDot q y + B y) ^ 2 ≤
        2 * ((7 / 4 * H) ^ d * (κ' * H * vecEuclideanNorm q) ^ 2) +
        2 * ((1.5 * H) ^ d * (3.2 * b * vecEuclideanNorm q) ^ 2) := by
  have hW : volume (cube xc (7 / 4 * H)) ≠ 0 ∧ volume (cube xc (7 / 4 * H)) ≠ ⊤ := by
    rw [Foundations.PoincareForms.volume_cube _ (by positivity)]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  have hQW : cube xc (1.5 * H) ⊆ cube xc (7 / 4 * H) := by
    intro y hy
    refine UpdateCompetitor.cmp_mem_cube.mpr fun i => ?_
    exact (UpdateCompetitor.cmp_mem_cube.mp hy i).trans_le (by linarith only [hH])
  have hdot : Continuous fun x : Vec d => vecDot q x := by
    unfold vecDot
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hwm : AEStronglyMeasurable (fun x => u x - vecDot q x)
      (volume.restrict (cube xc (7 / 4 * H))) := hUm.sub hdot.aestronglyMeasurable
  have hw : avgLpNorm 2 (cube xc (7 / 4 * H)) (fun x => u x - vecDot q x) ≤
      ENNReal.ofReal (κ' * H * vecEuclideanNorm q) := by
    rwa [avgLpNorm_abs _ hwm] at hHc
  have h := sq_integral_sum_le (B := B) hQW (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    hW.1 hW.2 (by have := vecEuclideanNorm_nonneg q; positivity) hw hBm hBp
  have hvW : (volume (cube xc (7 / 4 * H))).toReal = (7 / 4 * H) ^ d := by
    rw [Foundations.PoincareForms.volume_cube _ (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hvQ : (volume (cube xc (1.5 * H))).toReal = (1.5 * H) ^ d := by
    rw [Foundations.PoincareForms.volume_cube _ (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvW, hvQ] at h
  exact h

end IsotropicDrift.UpdateStage2

end
