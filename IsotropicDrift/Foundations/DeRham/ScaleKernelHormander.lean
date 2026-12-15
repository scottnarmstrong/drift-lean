/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ScaleKernelBounds
public import PDEFoundation.Analysis.Newtonian.WeakType.HormanderIntegral

/-!
# An exterior integral bound for the adjoint scale kernel

The off-diagonal first-slot difference from the skew-potential construction integrates to a bound
independent of the positive truncation. The translated radial tail is reused
from PDEFoundation's Newtonian weak-type proof.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE PDE.NewtonWeakType

/-- The Hörmander integral for the adjoint truncated affine scale kernel.
Here both compared source points stay in the ball containing the input
region of the adjoint. -/
theorem lintegral_affineScaleKernel_sub_left_exterior_le {d : ℕ} [NeZero d]
    {k : Vec d → ℝ} (hkc : Continuous k) {ε L R M : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 < R + M)
    (hk : ∀ y, k y ≠ 0 → vecEuclideanNorm y ≤ M)
    (hLip : ∀ u v, |k u - k v| ≤ L * vecEuclideanNorm (u - v))
    {x x' : Vec d} (hx : vecEuclideanNorm x ≤ R) (hx' : vecEuclideanNorm x' ≤ R)
    {r : ℝ} (hr : 0 < r) (hxx : vecEuclideanNorm (x - x') ≤ r) :
    (∫⁻ z in (euclideanBall x (2 * r))ᶜ,
      ENNReal.ofReal |affineScaleKernel ε k x z - affineScaleKernel ε k x' z|) ≤
      ENNReal.ofReal (hormanderConst d * (2 * L * (2 * (R + M)) ^ (d + 1))) := by
  let A : ℝ := 2 * L * (2 * (R + M)) ^ (d + 1)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hr2 : 0 < 2 * r := by positivity
  have hpt z (hz : z ∈ (euclideanBall x (2 * r))ᶜ) :
      ENNReal.ofReal |affineScaleKernel ε k x z - affineScaleKernel ε k x' z| ≤
        ENNReal.ofReal (A * r) *
          ENNReal.ofReal (vecEuclideanNorm (z - x) ^ (-((d : ℝ) + 1))) := by
    have hz' : 2 * r ≤ vecEuclideanNorm (z - x) := by
      by_contra! h
      exact hz ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr2).mpr h)
    have hdist : 0 < vecEuclideanNorm (z - x) := hr2.trans_le hz'
    have hgap : 2 * vecEuclideanNorm (x - x') ≤ vecEuclideanNorm (x - z) := by
      rw [vecEuclideanNorm_sub_comm x z]
      exact (mul_le_mul_of_nonneg_left hxx (by norm_num)).trans hz'
    rw [← ENNReal.ofReal_mul (mul_nonneg hA hr.le)]
    apply ENNReal.ofReal_le_ofReal
    have h := abs_affineScaleKernel_sub_left_le hkc hε hL hD hk hLip hx hx'
      (by rwa [vecEuclideanNorm_sub_comm x z]) hgap
    rw [vecEuclideanNorm_sub_comm x z] at h
    refine h.trans ?_
    rw [Real.rpow_neg hdist.le, show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxx hA) (by positivity)
  calc
    _ ≤ ∫⁻ z in (euclideanBall x (2 * r))ᶜ, ENNReal.ofReal (A * r) *
          ENNReal.ofReal (vecEuclideanNorm (z - x) ^ (-((d : ℝ) + 1))) :=
      setLIntegral_mono' (measurableSet_euclideanBall x _).compl hpt
    _ = ENNReal.ofReal (A * r) * ENNReal.ofReal
          ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal * (2 * r)⁻¹) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_compl_euclideanBall_comp_sub x (2 * r)
          (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) + 1)))),
        lintegral_compl_euclideanBall_tail hr2]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hA hr.le)]
      congr 1
      unfold hormanderConst
      field_simp
      ring

end IsotropicDrift.Foundations.DeRham
