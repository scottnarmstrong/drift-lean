/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.CrescentPoincare

/-!
# Physical parent balls and their normalized walls

The parent spheres in Section 3 of an earlier version, pass through
the child center. This gives the exact wall inequalities used in Section 4 of an earlier version.
-/

public section

open PDE Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem vecDot_smul_left' (c : ℝ) (u v : Vec d) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem vecDot_smul_right' (c : ℝ) (u v : Vec d) :
    vecDot u (c • v) = c * vecDot u v := by
  rw [vecDot_comm u, vecDot_smul_left', vecDot_comm v u]

private theorem sq_parent_wall_formula {z c y : Vec d} {b R : ℝ} (hb : 0 < b)
    (hparent : vecEuclideanNorm (z - c) = b) :
    vecNormSq (z + R • y - c) - b ^ 2 =
      (2 * b * R) * (vecDot (b⁻¹ • (z - c)) y + R / (2 * b) * vecNormSq y) := by
  have hs : vecNormSq (z - c) = b ^ 2 := by rw [← vecEuclideanNorm_sq, hparent]
  rw [show z + R • y - c = (z - c) + R • y by abel, vecNormSq_add_expand,
    hs, vecNormSq_smul, vecDot_smul_left', vecDot_smul_right']
  field_simp
  ring

private theorem mem_parent_exterior_iff {z c y : Vec d} {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hparent : vecEuclideanNorm (z - c) = b) :
    z + R • y ∉ euclideanClosedBall c b ↔
      0 < vecDot (b⁻¹ • (z - c)) y + R / (2 * b) * vecNormSq y := by
  change ¬ vecNormSq (z + R • y - c) ≤ b ^ 2 ↔ _
  rw [not_le, ← sub_pos, sq_parent_wall_formula hb hparent]
  exact mul_pos_iff_of_pos_left (by positivity : 0 < 2 * b * R)

/-- When the represented parent spheres pass through the child center,
the physical crescent is precisely the child shell with those closed balls
removed. The linear rows are the outward normals. -/
theorem physicalCrescent_eq_sdiff_parent_balls (J : Finset (Fin d))
    (T : Vec d →L[ℝ] Vec d) (β z : Vec d) (c : Fin d → Vec d) (b : Fin d → ℝ)
    {R : ℝ} (hR : 0 < R) (hb : ∀ i ∈ J, 0 < b i)
    (hparent : ∀ i ∈ J, vecEuclideanNorm (z - c i) = b i)
    (hT : ∀ i ∈ J, ∀ y, T y i = vecDot ((b i)⁻¹ • (z - c i)) y)
    (hβ : ∀ i ∈ J, β i = R / (2 * b i)) :
    physicalCrescent J T β z R =
      roundAnnulus z R (2 * R) \ (⋃ i ∈ J, euclideanClosedBall (c i) (b i)) := by
  ext x
  rw [mem_physicalCrescent_iff J T β z hR, mem_unitCrescent, mem_sdiff]
  let y := R⁻¹ • (x - z)
  have hx : z + R • y = x := by
    rw [show y = R⁻¹ • (x - z) from rfl, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      add_sub_cancel]
  have hRad : y ∈ roundAnnulus 0 1 2 ↔ x ∈ roundAnnulus z R (2 * R) := by
    change (1 < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < 2) ↔
      R < vecEuclideanNorm (x - z) ∧ vecEuclideanNorm (x - z) < 2 * R
    simp only [y, sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
    rw [lt_div_iff₀ hR, div_lt_iff₀ hR, one_mul]
  rw [hRad]
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion, not_exists]
  exact forall₂_congr fun i hi => by
    rw [hT i hi, hβ i hi, ← mem_parent_exterior_iff (hb i hi) hR (hparent i hi), hx]

end IsotropicDrift.Foundations.Neumann
