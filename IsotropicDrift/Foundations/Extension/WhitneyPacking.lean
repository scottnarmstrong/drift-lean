/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.WhitneyGeometry

/-!
# Packing Whitney cubes with comparable scales

Section 4 of an earlier version. A collection of distinct Whitney cells of side at
least `l`, contained in a sup ball of radius `R`, has cardinal at most
`(2 * R / l) ^ d`. This also controls multiplicity when interior chains are
charged to exterior cells.
-/

public section

open Set Metric MeasureTheory PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Each half-side open Whitney cube lies in the corresponding closed sup ball. -/
theorem dist_whitney_center_le {σ : ℝ} (W : WhitneyCover V σ) (i : W.ι)
    {x : Vec d} (hx : x ∈ W.cube i) : dist x (W.center i) ≤ W.side i / 2 :=
  dist_dyadicCenter_le (centeredAxisCube_subset_dyadicCube _ _ hx)

/-- Volume packing for a finite set of Whitney cubes contained in one sup ball. -/
theorem card_le_whitney_packing {σ : ℝ} (W : WhitneyCover V σ) (S : Finset W.ι)
    (z : Vec d) {l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R)
    (hside : ∀ i ∈ S, l ≤ W.side i)
    (hsub : ∀ i ∈ S, W.cube i ⊆ closedBall z R) :
    (S.card : ℝ) ≤ (2 * R / l) ^ d := by
  have hvol : ∑ i ∈ S, volume (W.cube i) ≤ volume (closedBall z R) := by
    rw [← measure_biUnion_finset (W.cube_pairwise_disjoint.set_pairwise _) (fun i _ =>
      W.measurableSet_cube i)]
    exact measure_mono (fun x hx => by
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx⟩
      exact hsub i hi hx)
  have hcube (i : W.ι) :
      volume (W.cube i) = ENNReal.ofReal (W.side i ^ d) := by
    change volume (centeredAxisCube (W.center i) (W.side i / 2)) = _
    rw [volume_centeredAxisCube _ (div_nonneg (W.side_pos i).le (by norm_num))]
    congr 2
    ring
  have hle : ENNReal.ofReal ((S.card : ℝ) * l ^ d) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
    have hsum : ∑ _i ∈ S, l ^ d = (S.card : ℝ) * l ^ d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hl.le _),
      ← volume_closedCenteredAxisCube z hR, closedCenteredAxisCube_eq_closedBall _ hR]
    exact (Finset.sum_le_sum (fun i hi =>
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hl.le (hside i hi) _)).trans_eq
        (hcube i).symm)).trans hvol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg (by norm_num) hR) _)).mp hle
  rw [div_pow, le_div_iff₀ (pow_pos hl _)]
  exact hreal

end IsotropicDrift.Foundations.Extension
