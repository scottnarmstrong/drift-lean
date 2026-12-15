/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.AnnulusCover
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Poincare.ConnectedCover

/-!
# Scale-invariant (L^2) Poincaré on round annuli

This is the mean-zero energy input for the annular Poincaré estimates, including the shell with radii (2t,3t)
in Section 7 of an earlier version and the round collar in Section 13.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations

open PDE

variable {d : ℕ}

/-- Squared mean-centered Poincaré on the unit-inner-radius template. -/
theorem exists_poincare_sq_on_roundAnnulus_one (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function (roundAnnulus (0 : Vec d) 1 q),
      (∫ x in roundAnnulus (0 : Vec d) 1 q,
        (u x - integralAverage (roundAnnulus (0 : Vec d) 1 q) u) ^ 2) ≤
      C * ∫ x in roundAnnulus (0 : Vec d) 1 q, vecNormSq (u.grad x) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨ι, hι, A, B, hcover, hA, hB, hseg⟩ := exists_segment_cover_roundAnnulus
    (d := d) zero_lt_one hq
  have hBopen (i : ι) : IsOpen (B i) := by
    obtain ⟨c, e, _, he, _⟩ := hB i
    rw [he]
    exact isOpen_euclideanBall _ _
  have hBpos (i : ι) : 0 < volume (B i) := by
    obtain ⟨c, e, he, heq, _⟩ := hB i
    rw [heq]
    exact volume_euclideanBall_pos c he
  refine Poincare.exists_poincare_sq_of_segment_cover (isOpen_roundAnnulus _ _ _)
    (isPreconnected_roundAnnulus_zero hd zero_lt_one hq)
    (volume_roundAnnulus_pos (by omega) _ zero_le_one hq)
    (volume_roundAnnulus_lt_top _ _ hq0.le) A B hcover
    (fun i => (hA i).1) (fun i => (hA i).2) (fun i => (hBopen i).measurableSet)
    hBpos (fun i => ?_) hseg (D := 2 * q) ?_
  · obtain ⟨_, _, _, _, h⟩ := hB i
    exact h
  · intro x hx y hy
    have hx' := (mem_roundAnnulus zero_le_one hq0).mp hx
    have hy' := (mem_roundAnnulus zero_le_one hq0).mp hy
    simp only [sub_zero] at hx' hy'
    calc
      vecEuclideanNorm (y - x) = vecEuclideanNorm (y + -x) := by rw [sub_eq_add_neg]
      _ ≤ vecEuclideanNorm y + vecEuclideanNorm (-x) := vecEuclideanNorm_add_le _ _
      _ ≤ 2 * q := by rw [vecEuclideanNorm_neg]; linarith [hx'.2, hy'.2]

private theorem integralAverage_dilate {U : Set (Vec d)} {a : ℝ} (ha : 0 < a)
    (u : H1Function U) :
    integralAverage (a • U) (u.dilate ha) = a * integralAverage U u := by
  calc
    _ = a * integralAverage (a • U) (fun x => u (a⁻¹ • x)) := by
      unfold integralAverage
      change (volume (a • U)).toReal⁻¹ * (∫ x in a • U, a * u (a⁻¹ • x)) = _
      rw [integral_const_mul]
      ring
    _ = _ := by rw [integralAverage_comp_inv_smul_smul_set_of_pos ha]

private theorem setIntegral_sq_sub_average_translate {U : Set (Vec d)}
    (u : H1Function U) (z : Vec d) :
    (∫ x in translateSet z U, (u.translate z x - integralAverage (translateSet z U)
      (u.translate z)) ^ 2) = ∫ x in U, (u x - integralAverage U u) ^ 2 := by
  have hm : integralAverage (translateSet z U) (u.translate z) = integralAverage U u :=
    integralAverage_comp_subRight_translateSet z U u
  rw [hm]
  exact setIntegral_comp_subRight_translateSet z U (fun x => (u x - integralAverage U u) ^ 2)

private theorem setIntegral_sq_sub_average_dilate {U : Set (Vec d)} {a : ℝ} (ha : 0 < a)
    (u : H1Function U) :
    (∫ x in a • U, (u.dilate ha x - integralAverage (a • U) (u.dilate ha)) ^ 2) =
      a ^ d * (a ^ 2 * ∫ x in U, (u x - integralAverage U u) ^ 2) := by
  rw [integralAverage_dilate ha u]
  calc
    _ = ∫ x in a • U, a ^ 2 * (u (a⁻¹ • x) - integralAverage U u) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change (a * u (a⁻¹ • x) - a * integralAverage U u) ^ 2 =
        a ^ 2 * (u (a⁻¹ • x) - integralAverage U u) ^ 2
      ring
    _ = _ := by
      rw [setIntegral_comp_inv_smul_smul_set_of_pos ha U
        (fun x => a ^ 2 * (u x - integralAverage U u) ^ 2), integral_const_mul, smul_eq_mul]

/-- Centered squared Poincaré is covariant under translation and positive
dilation, with the exact squared radius factor. -/
theorem poincare_sq_translate_smul {S : Set (Vec d)} {C : ℝ}
    (hS : ∀ f : H1Function S,
      (∫ x in S, (f x - integralAverage S f) ^ 2) ≤
        C * ∫ x in S, vecNormSq (f.grad x))
    (z : Vec d) {r : ℝ} (hr : 0 < r) (u : H1Function (translateSet z (r • S))) :
    (∫ x in translateSet z (r • S),
      (u x - integralAverage (translateSet z (r • S)) u) ^ 2) ≤
      C * r ^ 2 * ∫ x in translateSet z (r • S), vecNormSq (u.grad x) := by
  let U := translateSet z (r • S)
  let V := translateSet (-z) U
  let v : H1Function V := u.translate (-z)
  have hV : V = r • S := by
    dsimp only [V, U]
    rw [translateSet_translateSet, add_neg_cancel, translateSet_zero]
  have hscale : r⁻¹ • V = S := by
    rw [hV, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let w := v.dilate (inv_pos.mpr hr)
  have htransport (W : Set (Vec d)) (hW : W = S) (f : H1Function W) :
      (∫ x in W, (f x - integralAverage W f) ^ 2) ≤
        C * ∫ x in W, vecNormSq (f.grad x) := by
    subst W
    exact hS f
  have h' := htransport _ hscale w
  rw [show w = v.dilate (inv_pos.mpr hr) from rfl,
    setIntegral_sq_sub_average_dilate (inv_pos.mpr hr) v] at h'
  change r⁻¹ ^ d * (r⁻¹ ^ 2 * ∫ x in V, (v x - integralAverage V v) ^ 2) ≤
    C * ∫ x in r⁻¹ • V, vecNormSq (v.grad ((r⁻¹)⁻¹ • x)) at h'
  rw [setIntegral_comp_inv_smul_smul_set_of_pos (inv_pos.mpr hr) V
    (fun x => vecNormSq (v.grad x)), smul_eq_mul, mul_left_comm C,
    mul_le_mul_iff_of_pos_left (pow_pos (inv_pos.mpr hr) d)] at h'
  change r⁻¹ ^ 2 * (∫ x in translateSet (-z) U,
    (u.translate (-z) x - integralAverage (translateSet (-z) U) (u.translate (-z))) ^ 2) ≤
    C * ∫ x in translateSet (-z) U, vecNormSq (u.grad (x - (-z))) at h'
  rw [setIntegral_sq_sub_average_translate,
    setIntegral_comp_subRight_translateSet (-z) U (fun x => vecNormSq (u.grad x))] at h'
  rw [inv_pow, ← div_eq_inv_mul] at h'
  calc
    _ ≤ (C * ∫ x in U, vecNormSq (u.grad x)) * r ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hr)).mp h'
    _ = _ := by ring

/-- Squared Poincaré on an arbitrary translated and dilated round annulus.
Fixing the ratio (q) fixes the constant, and the only dependence on the inner
radius is the displayed factor (r^2). -/
theorem exists_poincare_sq_on_roundAnnulus (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z r (q * r)),
      (∫ x in roundAnnulus z r (q * r),
        (u x - integralAverage (roundAnnulus z r (q * r)) u) ^ 2) ≤
      C * r ^ 2 * ∫ x in roundAnnulus z r (q * r), vecNormSq (u.grad x) := by
  obtain ⟨C, hC, hunit⟩ := exists_poincare_sq_on_roundAnnulus_one (d := d) hd hq
  refine ⟨C, hC, fun z r hr => ?_⟩
  have hgeom : translateSet z (r • roundAnnulus (0 : Vec d) 1 q) =
      roundAnnulus z r (q * r) := by
    rw [smul_roundAnnulus hr, translateSet_roundAnnulus, smul_zero, zero_add, mul_one,
      mul_comm r q]
  rw [← hgeom]
  exact poincare_sq_translate_smul hunit z hr

/-- Mean-zero Poincaré for the radius-ratio form of a round annulus. -/
theorem exists_mean_zero_poincare_sq_on_roundAnnulus (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z r (q * r)),
      MeanZeroOn (roundAnnulus z r (q * r)) u →
      (∫ x in roundAnnulus z r (q * r), (u x) ^ 2) ≤
        C * r ^ 2 * ∫ x in roundAnnulus z r (q * r), vecNormSq (u.grad x) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_sq_on_roundAnnulus (d := d) hd hq
  refine ⟨C, hC, fun z r hr u hu => ?_⟩
  simpa only [integralAverage_eq_zero_of_meanZeroOn hu, sub_zero] using h z r hr u

/-- The fixed-proportion shell used for the mean-zero Neumann estimate in Section 7. -/
theorem exists_poincare_sq_on_shell_two_three (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (t : ℝ), 0 < t →
      ∀ u : H1Function (roundAnnulus z (2 * t) (3 * t)),
      MeanZeroOn (roundAnnulus z (2 * t) (3 * t)) u →
      (∫ x in roundAnnulus z (2 * t) (3 * t), (u x) ^ 2) ≤
        C * t ^ 2 * ∫ x in roundAnnulus z (2 * t) (3 * t), vecNormSq (u.grad x) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_sq_on_roundAnnulus (d := d) hd
    (q := 3 / 2) (by norm_num)
  refine ⟨4 * C, by positivity, fun z t ht u hu => ?_⟩
  have heq : (3 / 2 : ℝ) * (2 * t) = 3 * t := by ring
  have h' := h z (2 * t) (by positivity)
  rw [heq] at h'
  have hm := integralAverage_eq_zero_of_meanZeroOn hu
  have hc : C * (2 * t) ^ 2 = (4 * C) * t ^ 2 := by ring
  simpa only [hm, sub_zero, hc] using h' u

end IsotropicDrift.Foundations
