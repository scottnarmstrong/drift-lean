/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentNeumann

/-!
# Parent balls and the normalized crescent inequalities

At an attachment in Section 4 of an earlier version the child centre lies on each represented
parent sphere. Expanding the square gives the exact normalized inequalities
used by the crescent estimate, including the quadratic curvature term.
-/

public section

open Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem vecDot_smul_left (a : ℝ) (x y : Vec d) :
    vecDot (a • x) y = a * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- An attached parent gives the exact quadratic exterior condition when
the child is translated to the origin and rescaled by its own radius. -/
theorem notMem_parentClosedBall_iff_normalized {c p y : Vec d} {b R : ℝ}
    (hb : 0 < b) (hR : 0 < R) (hp : vecEuclideanNorm (c - p) = b) :
    R • y + c ∉ euclideanClosedBall p b ↔
      0 < vecDot (b⁻¹ • (c - p)) y + (R / (2 * b)) * vecNormSq y := by
  change ¬vecNormSq (R • y + c - p) ≤ b ^ 2 ↔ _
  have hvec : R • y + c - p = R • y + (c - p) := by abel
  have hnorm : vecNormSq (c - p) = b ^ 2 := by rw [← vecEuclideanNorm_sq, hp]
  rw [not_le, hvec, vecNormSq_add_expand, vecNormSq_smul,
    vecDot_smul_left, vecDot_comm y (c - p), hnorm, vecDot_smul_left]
  have he :
      (2 * b * R) * (b⁻¹ * vecDot (c - p) y + (R / (2 * b)) * vecNormSq y) =
        R ^ 2 * vecNormSq y + 2 * (R * vecDot (c - p) y) := by
    field_simp
    ring
  rw [← he, lt_add_iff_pos_left]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The scaled crescent is the round shell with the represented closed parent
balls removed, for the normalized frame rows and curvature coefficients. -/
theorem scaledPhysicalCrescent_eq_roundAnnulus_sdiff_parentBalls
    (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))
    (c : Vec d) {R q : ℝ} (hR : 0 < R) (p : Fin d → Vec d) (b : Fin d → ℝ)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, vecEuclideanNorm (c - p i) = b i)
    (hrow : ∀ i ∈ I, ∀ y, T y i = vecDot ((b i)⁻¹ • (c - p i)) y)
    (hβ : ∀ i ∈ I, β i = R / (2 * b i)) :
    scaledPhysicalCrescent c R T β I q =
      roundAnnulus c R (R * q) \ ⋃ i : I, euclideanClosedBall (p i.1) (b i.1) := by
  ext x
  let y := R⁻¹ • (x - c)
  have hxy : R • y + c = x := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  have hmem (S : Set (Vec d)) :
      x ∈ translateSet c (R • S) ↔ y ∈ S := by
    rw [mem_translateSet_iff_sub_mem]
    constructor
    · rintro ⟨z, hz, he⟩
      have hyz : y = z := by
        dsimp only [y]
        rw [← he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact hyz.symm ▸ hz
    · intro hy
      exact ⟨y, hy, by
        have h := congrArg (fun z : Vec d => z - c) hxy
        simpa only [add_sub_cancel_right] using h⟩
  have hround : translateSet c (R • roundAnnulus (0 : Vec d) 1 q) =
      roundAnnulus c R (R * q) := by
    rw [smul_roundAnnulus hR, translateSet_roundAnnulus, smul_zero, zero_add, mul_one]
  rw [scaledPhysicalCrescent, hmem, ← hround]
  change (y ∈ roundAnnulus (0 : Vec d) 1 q ∧
      ∀ i ∈ I, 0 < T y i + vecNormSq y * β i) ↔ _
  simp only [mem_sdiff, hmem, mem_iUnion, not_exists]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i
    rw [← hxy]
    apply (notMem_parentClosedBall_iff_normalized (hb i.1 i.2) hR (hp i.1 i.2)).mpr
    have hi := h i.1 i.2
    simpa only [hrow i.1 i.2, hβ i.1 i.2, mul_comm (vecNormSq y)] using hi
  · intro h i hi
    have hh := h ⟨i, hi⟩
    rw [← hxy] at hh
    rw [hrow i hi, hβ i hi, mul_comm (vecNormSq y)]
    exact (notMem_parentClosedBall_iff_normalized (hb i hi) hR (hp i hi)).mp hh

end IsotropicDrift.Foundations.Poincare
