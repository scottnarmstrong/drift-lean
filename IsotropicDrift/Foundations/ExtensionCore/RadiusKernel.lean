/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Foundations.Extension.ExteriorLocal

/-!
# Averaging kernels with a radius bounded away from zero

A positive lower cutoff on the observation radius lets the normalized
average approximate the kernel in Section 8 by locally Lipschitz
functions across the obstacle boundary.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Metric Filter
open scoped ENNReal NNReal

variable {d : ℕ} {depth η : Vec d → ℝ}

/-- Radial weight with a prescribed radius function. -/
@[expose] noncomputable def radiusWeight (depth η : Vec d → ℝ) (x y : Vec d) : ℝ :=
  η ((depth x)⁻¹ • (y - x))

theorem radiusWeight_eq_zero {x y : Vec d} (ht : 0 < depth x)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hy : y ∉ euclideanBall x (3 * depth x)) :
    radiusWeight depth η x y = 0 := by
  apply hzero
  change ¬ _ ∈ euclideanBall (0 : Vec d) 3
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 3),
    sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_lt_iff₀ ht]
  rwa [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)] at hy

private theorem norm_inv_sub_inv_le {a b t : ℝ} (ht : 0 < t)
    (ha : t / 2 ≤ a) (hb : t / 2 ≤ b) :
    |a⁻¹ - b⁻¹| ≤ 4 / t ^ 2 * |a - b| := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hab : 0 < a * b := mul_pos ha₀ hb₀
  have hden : t / 2 * (t / 2) ≤ a * b := mul_le_mul ha hb (by positivity) ha₀.le
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp
  rw [he, abs_div, abs_of_pos hab, abs_sub_comm b a]
  apply (div_le_iff₀ hab).2
  have hfour : 0 ≤ 4 / t ^ 2 := by positivity
  have hbase : 1 ≤ (4 / t ^ 2) * (a * b) := by
    calc
      1 = (4 / t ^ 2) * (t / 2 * (t / 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hfour
  calc
    |a - b| ≤ ((4 / t ^ 2) * (a * b)) * |a - b| :=
      le_mul_of_one_le_left (abs_nonneg _) hbase
    _ = _ := by ring

/-- A neighborhood of any point of positive radius has a common supporting ball
and a Lipschitz bound for all kernels, at the inverse radius scale. -/
theorem exists_lipschitzOnWith_radiusWeight_near {x : Vec d}
    (hdepth' : ∀ z w, |depth z - depth w| ≤ vecEuclideanNorm (z - w))
    (ht : 0 < depth x) {K : ℝ≥0} (hη : LipschitzWith K η)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ) :
    ∃ δ > 0, ∀ y,
      LipschitzOnWith
        (((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ))) / depth x).toNNReal
        (fun z => radiusWeight depth η z y) (ball x δ) ∧
      (y ∉ euclideanBall x (4 * depth x) →
        ∀ z ∈ ball x δ, radiusWeight depth η z y = 0) := by
  let t := depth x
  let D := Real.sqrt (d : ℝ)
  let δ := t / (8 * (D + 1))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear (z : Vec d) (hz : z ∈ ball x δ) : vecEuclideanNorm (z - x) < t / 8 := by
    have hd : dist z x < δ := mem_ball.mp hz
    have heq : δ * (8 * (D + 1)) = t := div_mul_cancel₀ _ (by positivity)
    have hprod := mul_lt_mul_of_pos_right hd (show 0 < 8 * (D + 1) by positivity)
    rw [heq] at hprod
    have hb := vecEuclideanNorm_le_sqrt_natCast_mul_norm (z - x)
    rw [← dist_eq_norm] at hb
    have h0 : 0 ≤ dist z x := dist_nonneg
    change vecEuclideanNorm (z - x) ≤ D * dist z x at hb
    nlinarith only [hprod, hb, h0]
  have hdepth (z : Vec d) (hz : z ∈ ball x δ) :
      t / 2 ≤ depth z ∧ depth z < 9 * t / 8 := by
    have h := (hdepth' z x).trans_lt (hnear z hz)
    change |depth z - t| < t / 8 at h
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    constructor <;> linarith only [hlo, hhi, ht]
  have hvanish (y : Vec d) (hy : y ∉ euclideanBall x (4 * t)) (z : Vec d) (hz : z ∈ ball x δ) :
      radiusWeight depth η z y = 0 := by
    obtain ⟨hlo, hhi⟩ := hdepth z hz
    have htz : 0 < depth z := by linarith
    apply radiusWeight_eq_zero htz hzero
    intro hy'
    exact hy (euclideanBall_subset_of_center_norm_add_le
      (c := x) (z := z) (by positivity : 0 < 3 * depth z)
      (by positivity : 0 < 4 * t) (by linarith only [hhi, hnear z hz, ht]) hy')
  refine ⟨δ, hδ, fun y => ⟨?_, hvanish y⟩⟩
  by_cases hy : y ∈ euclideanBall x (4 * t)
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    let a := depth z
    let b := depth w
    have ha := (hdepth z hz).1
    have hb := (hdepth w hw).1
    have ha₀ : 0 < a := by linarith only [ha, ht]
    have hinv : a⁻¹ ≤ 2 / t := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (show 0 < t / 2 by positivity) ha).trans_eq
        (by ring)
    have hab := (norm_inv_sub_inv_le ht ha hb).trans
      (mul_le_mul_of_nonneg_left (((hdepth' z w).trans (by
        simpa only [dist_eq_norm] using vecEuclideanNorm_le_sqrt_natCast_mul_norm (z - w)))) (show 0 ≤ 4 / t ^ 2 by positivity))
    have hyw : ‖y - w‖ ≤ 5 * t := by
      have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (show 0 < 4 * t by positivity)).mp hy
      have hwy : vecEuclideanNorm (y - w) ≤
          vecEuclideanNorm (y - x) + vecEuclideanNorm (x - w) := by
        simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (y - x) (x - w)
      rw [vecEuclideanNorm_sub_comm x w] at hwy
      exact (norm_le_vecEuclideanNorm _).trans (by linarith only [hwy, hy', hnear w hw, ht])
    have hsplit : a⁻¹ • (y - z) - b⁻¹ • (y - w) =
        a⁻¹ • (w - z) + (a⁻¹ - b⁻¹) • (y - w) := by
      simp only [smul_sub, sub_smul]
      abel
    have harg : dist (a⁻¹ • (y - z)) (b⁻¹ • (y - w)) ≤
        ((2 + 20 * D) / t) * dist z w := by
      rw [dist_eq_norm, hsplit]
      have hnorm := norm_add_le (a⁻¹ • (w - z)) ((a⁻¹ - b⁻¹) • (y - w))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha₀), ← dist_eq_norm, dist_comm w z] at hnorm
      refine hnorm.trans ?_
      calc
        _ ≤ 2 / t * dist z w + (4 / t ^ 2 * (D * dist z w)) * (5 * t) :=
          add_le_add (mul_le_mul_of_nonneg_right hinv dist_nonneg)
            (mul_le_mul hab hyw (norm_nonneg _) (by positivity))
        _ = _ := by field_simp; ring
    rw [Real.coe_toNNReal _ (by positivity)]
    have hη' := hη.dist_le_mul (a⁻¹ • (y - z)) (b⁻¹ • (y - w))
    refine hη'.trans ((mul_le_mul_of_nonneg_left harg K.coe_nonneg).trans_eq ?_)
    change (K : ℝ) * (((2 + 20 * D) / t) * dist z w) =
      ((K : ℝ) * (2 + 20 * D) / t) * dist z w
    ring
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [hvanish y hy z hz, hvanish y hy w hw, dist_self]
    positivity


/-- Multiplying by the kernel preserves integrability on finite observation
balls, or on any set on which the datum is integrable. -/
theorem integrableOn_radiusWeight_mul {u : Vec d → ℝ} {S : Set (Vec d)} (x : Vec d)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hu : IntegrableOn u S) :
    IntegrableOn (fun y => radiusWeight depth η x y * u y) S := by
  apply hu.abs.mono'
  · exact (hη.comp ((continuous_const (y := (depth x)⁻¹)).smul
      (continuous_id.sub (continuous_const (y := x))))).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, radiusWeight, abs_of_nonneg (hbounds _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hbounds _).2

/-- On a neighborhood of positive radius, one observation ball controls both
the absolute value and the Lipschitz constant of the numerator. -/
theorem radiusNumerator_on_ball {E : Set (Vec d)} {x : Vec d} {u : Vec d → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hdepth : ∀ z w, |depth z - depth w| ≤ vecEuclideanNorm (z - w))
    (ht : 0 < depth x) (hu : IntegrableOn u (euclideanBall x (4 * depth x) ∩ E)) :
    ∃ δ > 0, let S := euclideanBall x (4 * depth x) ∩ E
      let I := ∫ y in S, |u y|
      let N := fun z => ∫ y in E, radiusWeight depth η z y * u y
      LipschitzOnWith ((((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / depth x) * I).toNNReal)
        N (ball x δ) ∧ ∀ z ∈ ball x δ, |N z| ≤ I := by
  let t := depth x
  let B := euclideanBall x (4 * t)
  let S := B ∩ E
  let C := (L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t
  let I := ∫ y in S, |u y|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg (u y))
  obtain ⟨δ, hδ, hnear⟩ := exists_lipschitzOnWith_radiusWeight_near hdepth ht hL hzero
  have hcut (a : Vec d) (ha : a ∈ ball x δ) :
      (∫ y in E, radiusWeight depth η a y * u y) = ∫ y in S, radiusWeight depth η a y * u y := by
    change _ = ∫ y in B ∩ E, radiusWeight depth η a y * u y
    rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [(hnear y).2 hy a ha, zero_mul]
  have hij (z : Vec d) := integrableOn_radiusWeight_mul (depth := depth) z hL.continuous hbounds hu
  refine ⟨δ, hδ, LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_, fun z hz => ?_⟩
  · rw [hcut z hz, hcut w hw, Real.dist_eq, ← integral_sub (hij z) (hij w),
      Real.coe_toNNReal _ (mul_nonneg hC hI)]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ y in S, (C * dist z w) * |u y| := by
        apply integral_mono ((hij z).sub (hij w)).abs (hu.abs.const_mul _)
        intro y
        change |radiusWeight depth η z y * u y - radiusWeight depth η w y * u y| ≤ _
        rw [← sub_mul, abs_mul]
        have h := (hnear y).1.dist_le_mul z hz w hw
        rw [Real.dist_eq, Real.coe_toNNReal _ hC] at h
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [I]; ring
  · change |∫ y in E, radiusWeight depth η z y * u y| ≤ I
    rw [hcut z hz]
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono (hij z).abs hu.abs
    intro y
    change |radiusWeight depth η z y * u y| ≤ |u y|
    rw [abs_mul, radiusWeight, abs_of_nonneg (hbounds _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbounds _).2

end IsotropicDrift.Foundations.ExtensionCore

end
