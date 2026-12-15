/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.RoundSecondOrderBound
public import IsotropicDrift.Foundations.Neumann.FluxAffine

/-!
# The (L^{2d}) scalar lift into (L^infty)

This is the (R^{1/2}) estimate for (G^0) in Section 4 of an earlier version, with the raw, unnormalized datum norm.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem radius_factor_two_mul_dim (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal R *
      (ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (ENNReal.ofReal (2 * (d : ℝ))).toReal)) =
      ENNReal.ofReal (Real.sqrt R) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul hR.le]
  congr 1
  have hPow : ((R ^ d)⁻¹) ^ (1 / (2 * (d : ℝ))) = R ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    congr 1
    field_simp [hd'.ne']
  rw [hPow, Real.sqrt_eq_rpow]
  calc
    R * R ^ (-(1/2 : ℝ)) = R ^ (1 : ℝ) * R ^ (-(1/2 : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hR]; norm_num

private theorem scalar_norm_pullback (z : Vec d) {R : ℝ} (hR : 0 < R)
    {U : Set (Vec d)} (p : ℝ≥0∞) (f : Vec d → ℝ) :
    eLpNorm (fun x => R * f (R • x + z)) p (volumeOn U) =
      ENNReal.ofReal R * (ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p.toReal) *
        eLpNorm f p (volumeOn (translateSet z (R • U)))) := by
  change eLpNorm (R • (fun x : Vec d => f (R • x + z))) p (volumeOn U) = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hR.le, eLpNorm_comp_affine_eq z hR]

private theorem exists_scalar_sup_on_annular_template (hd : 2 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    let U := roundAnnulus (0 : Vec d) a b
    let p : ℝ := 2 * d
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (u : H1Function U) {f : Vec d → ℝ}
      (_ : IsWeakSolution u f 0) (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) ∞ (volumeOn U) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  let U := roundAnnulus (0 : Vec d) a b
  let p : ℝ := 2 * d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 2 ≤ p := by dsimp [p]; linarith
  have hdp : (d : ℝ) < p := by dsimp [p]; linarith
  obtain ⟨C, _, hC⟩ := exists_coordinate_w1p_bound_on_roundAnnulus_zero hd ha hab hp
  obtain ⟨M, hM, hMorrey⟩ := exists_ae_bound_w1p_on_roundAnnulus_zero hd ha hab hdp
  let K := ((d : ℝ≥0∞) * M) * ENNReal.ofReal C
  refine ⟨K, ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hM)
    ENNReal.ofReal_lt_top, fun u f hu hf => ?_⟩
  choose D hD hB using hC u hu hf
  have hCoord (i : Fin d) :
      ∀ᵐ x ∂volumeOn U, ENNReal.ofReal |u.grad x i| ≤
        (M * ENNReal.ofReal C) * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
    filter_upwards [hMorrey (D i)] with x hx
    rw [Real.enorm_eq_ofReal_abs, hD i] at hx
    exact hx.trans ((mul_le_mul_right (hB i) M).trans_eq (by ac_rfl))
  have hA : ∀ᵐ x ∂volumeOn U, ‖vecEuclideanNorm (u.grad x)‖ₑ ≤
      K * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
    filter_upwards [ae_all_iff.mpr hCoord] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    calc
      _ ≤ ENNReal.ofReal (∑ i, |u.grad x i|) := ENNReal.ofReal_le_ofReal
        (vecEuclideanNorm_le_sum_abs _)
      _ = ∑ i, ENNReal.ofReal |u.grad x i| :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)
      _ ≤ ∑ _ : Fin d, (M * ENNReal.ofReal C) * eLpNorm f (ENNReal.ofReal p) (volumeOn U) :=
        Finset.sum_le_sum fun i _ => hx i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, K, mul_assoc]
  have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (u.grad x)) (volumeOn U) :=
    u.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_enorm_bound hA

/-- On the physical annulus, the scalar Neumann lift obeys the
(R^{1/2}) gradient bound of Section 4 of an earlier version. -/
theorem exists_scalar_gradient_sup_bound_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let A := roundAnnulus z (R * a) (R * b)
      let p : ℝ := 2 * d
      ∀ (u : H1Function A) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
        (_ : MemLp f (ENNReal.ofReal p) (volumeOn A)),
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) ∞ (volumeOn A) ≤
          C * ENNReal.ofReal (Real.sqrt R) * eLpNorm f (ENNReal.ofReal p) (volumeOn A) := by
  obtain ⟨C, hC, hT⟩ := exists_scalar_sup_on_annular_template hd ha hab
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hR]
  intro u f hu hf
  obtain ⟨v, hv, hsol⟩ := hu.pullback_affine z hR
  have hzero : (fun x => (0 : Vec d → Vec d) (R • x + z)) = 0 := by
    funext x
    exact (Pi.zero_apply (M := fun _ : Vec d => Vec d) (R • x + z))
  rw [hzero] at hsol
  have hf' := ((memLp_comp_affine_iff z hR f).mpr hf).const_mul R
  have h := hT v hsol hf'
  rw [hv, eLpNorm_comp_affine_eq z hR ∞ (fun x => vecEuclideanNorm (u.grad x)),
    ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul,
    scalar_norm_pullback z hR] at h
  rw [← mul_assoc, ← mul_assoc, mul_assoc C, radius_factor_two_mul_dim (by omega : 0 < d) hR] at h
  exact h

end IsotropicDrift.Foundations.Neumann
