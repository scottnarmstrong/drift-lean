/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import PDEFoundation.Measure.BallVolume

/-!
# Zero-trace Sobolev and Poincaré bounds on a piece

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem twoStar_real (hd : 3 ≤ d) :
    ((sobolevTwoStar d : ℝ≥0∞)).toReal = 2 * d / ((d : ℝ) - 2) := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd]
  unfold sobolevConjugate
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith only [h]))]
  ring

private theorem piece_exponents (hd : 3 ≤ d) :
    1 / (testExponent d).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal =
        1 / (2 * (d : ℝ)) ∧
      1 / (2 : ℝ≥0∞).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal =
        1 / (d : ℝ) := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (2 * (d : ℝ)) := by linarith only [h]
  have hd0 : 0 < (d : ℝ) := by linarith only [h]
  rw [twoStar_real hd, testExponent, ENNReal.toReal_ofReal
    (div_nonneg hp.le (by linarith only [h])), ENNReal.toReal_ofNat]
  rw [one_div_div, one_div_div]
  constructor <;> field_simp <;> ring

private theorem eLpNorm_h10_le_volume (hd : 3 ≤ d) {D : Set (Vec d)} (hD : MeasurableSet D)
    {p : ℝ≥0∞} (hp : p ≤ sobolevTwoStar d) (u : H10Function D) :
    eLpNorm u.toFun p (volume.restrict D) ≤
      (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict D) *
        volume D ^ (1 / p.toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal) := by
  have h := eLpNorm_indicator_h10_le hd hp u hD
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hD, volumeOn,
    Measure.restrict_restrict hD, inter_self, Measure.restrict_apply_self] at h
  exact h

private theorem ofReal_pow_rpow (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.ofReal (r ^ d) ^ q = ENNReal.ofReal (r ^ ((d : ℝ) * q)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr.le _) hq, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le]

/-- A zero-trace discrepancy on a piece contained in a ball of radius r
has the local unnormalized norms used in e.end.pieces. The same constant,
depending only on d, works for all radii, centers and open pieces. -/
theorem exists_piece_sobolev_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      ∀ {D : Set (Vec d)}, IsOpen D → D ⊆ euclideanBall z r →
      ∀ w : H10Function D,
        eLpNorm w.toFun (testExponent d) (volume.restrict D) ≤
          ENNReal.ofReal (C * Real.sqrt r) *
            eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict D) ∧
        eLpNorm w.toFun 2 (volume.restrict D) ≤ ENNReal.ofReal (C * r) *
          eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict D) := by
  let v := volume (euclideanBall (0 : Vec d) 1)
  let L : ℝ≥0∞ := max (v ^ (1 / (2 * (d : ℝ)))) (v ^ (1 / (d : ℝ)))
  let C := (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) * L
  have hv : v ≠ ⊤ := volume_euclideanBall_ne_top _ (by norm_num)
  have hL : L ≠ ⊤ := by
    apply ne_of_lt
    refine max_lt ?_ ?_
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hv
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hv
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hL
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro z r hr D hD hsub w
  have hvol := (measure_mono hsub).trans_eq (volume_euclideanBall_eq_unit_mul_of_pos z hr)
  have hDreal : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDreal2 : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hq := (testExponent_lt_twoStar hd).le
  have h2 : (2 : ℝ≥0∞) ≤ sobolevTwoStar d := by
    rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    unfold sobolevConjugate
    exact (le_div_iff₀ (sub_pos.mpr hDreal2)).2 (by ring_nf; linarith)
  have hvolPow (q : ℝ) (hq : 0 ≤ q) (hvq : v ^ q ≤ L) :
      volume D ^ q ≤ ENNReal.ofReal (r ^ ((d : ℝ) * q)) * L := by
    refine (ENNReal.rpow_le_rpow hvol hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ofReal_pow_rpow r hr q hq]
    exact mul_le_mul_right hvq _
  have ha : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by
    field_simp
  have hb : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_div_cancel₀ _ hDreal.ne'
  have he := piece_exponents hd
  constructor
  · have h := eLpNorm_h10_le_volume hd hD.measurableSet hq w
    rw [he.1] at h
    refine h.trans ((mul_le_mul_right (hvolPow _ (by positivity) (le_max_left _ _)) _).trans_eq ?_)
    rw [ha, ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    dsimp only [C]
    ac_rfl
  · have h := eLpNorm_h10_le_volume hd hD.measurableSet h2 w
    rw [he.2] at h
    refine h.trans ((mul_le_mul_right (hvolPow _ (by positivity) (le_max_right _ _)) _).trans_eq ?_)
    rw [hb, Real.rpow_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    dsimp only [C]
    ac_rfl

end IsotropicDrift.Foundations.DirichletCore
