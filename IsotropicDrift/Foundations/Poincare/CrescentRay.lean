/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall

/-!
# The radial inverse of the crescent chart

The radial straightening in Section 4 of an earlier version, uses the unique positive
intersection of a ray with a translated unit sphere in the coordinates of the
inverse linear map. The explicit quadratic root proves the assertion the annular Poincaré estimates
needs at each radius.
-/

public section

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- The positive ray parameter solving `|t w - b| = 1` when `|b| < 1`. -/
@[expose] noncomputable def rayParameter (w b : Vec d) : ℝ :=
  (vecDot w b + Real.sqrt (vecDot w b ^ 2 + vecNormSq w * (1 - vecNormSq b))) /
    vecNormSq w

private theorem vecNormSq_smul_sub (t : ℝ) (w b : Vec d) :
    vecNormSq (t • w - b) = vecNormSq w * t ^ 2 - 2 * vecDot w b * t + vecNormSq b := by
  rw [sub_eq_add_neg, vecNormSq_add_expand, vecNormSq_neg, vecNormSq_smul]
  have h : vecDot (t • w) (-b) = -(t * vecDot w b) := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

private theorem vecNormSq_pos {w : Vec d} (hw : w ≠ 0) : 0 < vecNormSq w :=
  lt_of_le_of_ne (vecNormSq_nonneg w) (fun h => hw (vecNormSq_eq_zero h.symm))

/-- The positive intersection exists for a nonzero direction and a translation
strictly inside the unit sphere. -/
theorem rayParameter_pos_and_spec {w b : Vec d}
    (hw : w ≠ 0) (hb : vecNormSq b < 1) :
    0 < rayParameter w b ∧ vecNormSq (rayParameter w b • w - b) = 1 := by
  let a := vecNormSq w
  let c := vecDot w b
  let v := Real.sqrt (c ^ 2 + a * (1 - vecNormSq b))
  have ha : 0 < a := vecNormSq_pos hw
  have hlt : c ^ 2 < c ^ 2 + a * (1 - vecNormSq b) :=
    lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr hb))
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = c ^ 2 + a * (1 - vecNormSq b) :=
    Real.sq_sqrt ((sq_nonneg c).trans hlt.le)
  have hvabs : |c| < v := by
    apply (sq_lt_sq₀ (abs_nonneg _) hv).mp
    rwa [sq_abs, hv2]
  have hcv : 0 < c + v := by linarith only [hvabs, neg_le_abs c]
  have ht : rayParameter w b = (c + v) / a := rfl
  refine ⟨ht ▸ div_pos hcv ha, ?_⟩
  rw [vecNormSq_smul_sub, ht]
  change a * ((c + v) / a) ^ 2 - 2 * c * ((c + v) / a) + vecNormSq b = 1
  apply (mul_left_cancel₀ ha.ne' : _)
  calc
    _ = v ^ 2 - c ^ 2 + a * vecNormSq b := by field_simp; ring
    _ = a * 1 := by rw [hv2]; ring

/-- The positive intersection parameter is unique. -/
theorem eq_rayParameter_of_pos_of_vecNormSq_eq_one {w b : Vec d} {t : ℝ}
    (hw : w ≠ 0) (hb : vecNormSq b < 1) (ht : 0 < t)
    (he : vecNormSq (t • w - b) = 1) : t = rayParameter w b := by
  obtain ⟨hu, hEq⟩ := rayParameter_pos_and_spec hw hb
  let u := rayParameter w b
  let a := vecNormSq w
  let c := vecDot w b
  have ha : 0 < a := vecNormSq_pos hw
  rw [vecNormSq_smul_sub] at he hEq
  change a * t ^ 2 - 2 * c * t + vecNormSq b = 1 at he
  change a * u ^ 2 - 2 * c * u + vecNormSq b = 1 at hEq
  have hfac : (t - u) * (a * (t + u) - 2 * c) = 0 := by
    calc
      _ = (a * t ^ 2 - 2 * c * t + vecNormSq b) -
          (a * u ^ 2 - 2 * c * u + vecNormSq b) := by ring
      _ = _ := by rw [he, hEq, sub_self]
  have hp : 0 < a * (t + u) - 2 * c := by
    have haux : (a * t - 2 * c) * t = 1 - vecNormSq b := by
      calc
        _ = (a * t ^ 2 - 2 * c * t + vecNormSq b) - vecNormSq b := by ring
        _ = _ := by rw [he]
    have hp₀ : 0 < a * t - 2 * c := by
      apply (mul_pos_iff_of_pos_right ht).mp
      rw [haux]
      exact sub_pos.mpr hb
    have hpos : 0 < a * u := mul_pos ha hu
    linarith only [hp₀, hpos]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hp.ne')

end IsotropicDrift.Foundations.Poincare
