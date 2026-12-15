/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.NormAvg
public import IsotropicDrift.Proofs.Moments2.Cells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering `Z` by unmarked cells (Section 14)

"Covering `Z` by unmarked cells, the drift term of the lemma is at most …": if
`Z ⊆ ⋃_{j ∈ J} q_j` and `‖f‖_{L̲^p(q_j)} ≤ E` for the cells `q_j` of side `r`, then
`‖f‖_{L^p(Z)} ≤ (#J r^d)^{1/p} E` (unnormalized norm on `Z`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The closed cell of side `r` is the sup-norm closed ball of radius `r/2`. -/
theorem sparse_momCell_eq_closedBall {r : ℝ} (hr : 0 < r) (j : Fin d → ℤ) :
    momCell r j = Metric.closedBall (r • latticePoint j) (r / 2) := by
  ext y
  rw [momCell_eq_pi hr, Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  simp only [mem_pi, mem_univ, forall_true_left, mem_Icc, Real.dist_eq, abs_le]
  refine forall_congr' fun i => ?_
  have : (r • latticePoint j) i = r * (j i : ℝ) := rfl
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- The volume of a closed cell of side `r`. -/
theorem sparse_volume_momCell {r : ℝ} (hr : 0 < r) (j : Fin d → ℤ) :
    volume (momCell r j) = ENNReal.ofReal (r ^ d) := by
  rw [sparse_momCell_eq_closedBall hr, Real.volume_pi_closedBall _ (by positivity),
    Fintype.card_fin]
  congr 1; ring

private theorem sparse_lintegral_biUnion_le {ι : Type*} (J : Finset ι) (Q : ι → Set (Vec d))
    (g : Vec d → ℝ≥0∞) :
    ∫⁻ x in ⋃ j ∈ J, Q j, g x ≤ ∑ j ∈ J, ∫⁻ x in Q j, g x := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le g _ _).trans (add_le_add le_rfl ih)

/-- **Norm on a set covered by cells.** `p`-th power form. -/
theorem sparse_eLp_pow_le_cover {p : ℕ} (hp : p ≠ 0) {ι : Type*} (J : Finset ι)
    (Q : ι → Set (Vec d)) {Z : Set (Vec d)} (hZ : Z ⊆ ⋃ j ∈ J, Q j)
    (hQ0 : ∀ j ∈ J, volume (Q j) ≠ 0) (hQ : ∀ j ∈ J, volume (Q j) ≠ ∞) {f : Vec d → ℝ}
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hMQ : ∀ j ∈ J, avgLpNorm p (Q j) f ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict Z)) :
    eLpNorm f p (volume.restrict Z) ^ p ≤ ∑ j ∈ J, volume (Q j) * M ^ p := by
  have h1 : eLpNorm f p (volume.restrict Z) ^ p = ∫⁻ x in Z, ‖f x‖ₑ ^ p := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict Z) (f := f)
      (p := (p : NNReal)) (by exact_mod_cast hp) hf
    simpa only [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.coe_natCast] using h
  rw [h1]
  refine (lintegral_mono_set hZ).trans ((sparse_lintegral_biUnion_le J Q _).trans ?_)
  exact Finset.sum_le_sum fun j hj => sparse_lintegral_le hp (hQ0 j hj) (hQ j hj) hM (hMQ j hj)

/-- **Norm on a set covered by `N` cells of side `r`**:
`‖f‖_{L^p(Z)} ≤ (N r^d)^{1/p} E`. -/
theorem sparse_eLp_cover_cells {p : ℕ} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) (J : Finset (Fin d → ℤ))
    {Z : Set (Vec d)} (hZ : Z ⊆ ⋃ j ∈ J, momCell r j) {f : Vec d → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hEj : ∀ j ∈ J, avgLpNorm p (momCell r j) f ≤ ENNReal.ofReal E)
    (hf : AEStronglyMeasurable f (volume.restrict Z)) :
    eLpNorm f p (volume.restrict Z) ≤
      ENNReal.ofReal (((J.card : ℝ) * r ^ d) ^ (1 / (p : ℝ)) * E) := by
  have hvol (j : Fin d → ℤ) : volume (momCell r j) = ENNReal.ofReal (r ^ d) :=
    sparse_volume_momCell hr j
  have h := sparse_eLp_pow_le_cover hp J (fun j => momCell r j) hZ
    (fun j _ => by rw [hvol]; exact (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne')
    (fun j _ => by rw [hvol]; exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top hEj hf
  simp only [hvol, Finset.sum_const, nsmul_eq_mul] at h
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hq : 0 ≤ (J.card : ℝ) * r ^ d := by positivity
  have hroot : (((J.card : ℝ) * r ^ d) ^ (1 / (p : ℝ)) * E) ^ p = ((J.card : ℝ) * r ^ d) * E ^ p := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq, one_div, inv_mul_cancel₀ hp'.ne',
      Real.rpow_one]
  refine (ENNReal.pow_le_pow_left_iff hp).mp ?_
  rw [← ENNReal.ofReal_pow (by positivity), hroot]
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hE,
    ENNReal.ofReal_natCast, mul_assoc]

end IsotropicDrift.Construction

end
