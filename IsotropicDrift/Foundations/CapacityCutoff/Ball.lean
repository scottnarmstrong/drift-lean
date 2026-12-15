/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.Ramp
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Measure.BallVolume

/-! # Euclidean and quotient-distance capacity cutoffs

An intermediate ramp endpoint leaves room for the topological support. For a
general distance function the geometric input is containment of its closed
sublevel set. The ball estimate follows by using the ordinary distance to the center.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open Set MeasureTheory PDE PDE.Ch4Infra HarnackTools

variable {d : ℕ}

/-- Ramp estimates in terms of the sublevels of a Euclidean (1)-Lipschitz scalar. -/
theorem ramp_comp_capacity_bounds {q : Vec d → ℝ} (hq : EucLip 1 q) {r s : ℝ}
    (hrs : r < s) :
    EucLip (s - r)⁻¹ (fun x => ramp r s (q x)) ∧
      (∀ x, 0 ≤ ramp r s (q x) ∧ ramp r s (q x) ≤ 1) ∧
      (∀ x, q x ≤ r → ramp r s (q x) = 1) ∧
      tsupport (fun x => ramp r s (q x)) ⊆ {x | q x ≤ s} ∧
      ∀ x, vecEuclideanNorm (classicalGradient (fun y => ramp r s (q y)) x) ≤ (s - r)⁻¹ := by
  have hK := inv_nonneg.mpr (sub_pos.mpr hrs).le
  have hlip : EucLip (s - r)⁻¹ (fun x => ramp r s (q x)) := by
    intro x y
    rw [← div_eq_inv_mul]
    refine (abs_ramp_sub_le r s (q x) (q y) hrs).trans ?_
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hrs.le)
    simpa only [one_mul] using hq x y
  refine ⟨hlip, fun x => ⟨ramp_nonneg r s (q x) hrs, ramp_le_one r s (q x)⟩,
    fun _ hx => ramp_eq_one hrs hx, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_le (hq.continuous zero_le_one) continuous_const)
    intro x hx
    exact le_of_not_ge fun hs => hx (ramp_eq_zero hs)
  · intro x
    by_cases hd : DifferentiableAt ℝ (fun y => ramp r s (q y)) x
    · exact hlip.vecEuclideanNorm_classicalGradient_le hK hd
    · have hg : classicalGradient (fun y => ramp r s (q y)) x = 0 := by
        funext i
        rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hd]
        rfl
      rw [hg, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hK

private theorem energy_le_of_gradient_bound {f : Vec d → ℝ} {K R : ℝ} (c : Vec d)
    (hR : 0 < R) (hs : tsupport f ⊆ euclideanBall c R)
    (hg : ∀ x, vecEuclideanNorm (classicalGradient f x) ≤ K) :
    ∫ x, vecEuclideanNorm (classicalGradient f x) ^ 2 ≤
      K ^ 2 * (volume (euclideanBall c R)).toReal := by
  have hz : ∀ x ∉ euclideanBall c R, vecEuclideanNorm (classicalGradient f x) ^ 2 = 0 := by
    intro x hx
    have hgrad : classicalGradient f x = 0 := by
      funext i
      rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
      rfl
    rw [hgrad, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := euclideanBall c R)
    (f := fun x => vecEuclideanNorm (classicalGradient f x) ^ 2) (C := K ^ 2)
    (lt_top_iff_ne_top.mpr (volume_euclideanBall_ne_top c hR.le)) (fun x _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hg x) 2)
  exact (le_abs_self _).trans (hi.trans_eq (by rw [Measure.real]))

/-- The ball cutoff and its quotient-distance variant. The two geometric inclusions
are automatic for the ordinary distance to the center. -/
theorem exists_capacity_ramp_comp (c : Vec d) {a b ℓ : ℝ} (ha : 1 < a) (hab : a < b)
    (hℓ : 0 < ℓ) {q : Vec d → ℝ} (hq : EucLip 1 q)
    (hin : euclideanClosedBall c (a * ℓ) ⊆ {x | q x ≤ a * ℓ})
    (hout : {x | q x ≤ (a + b) / 2 * ℓ} ⊆ euclideanBall c (b * ℓ)) :
    ∃ ξ : ℝ → ℝ,
      EucLip (2 / ((b - a) * ℓ)) (fun x => ξ (q x)) ∧
      tsupport (fun x => ξ (q x)) ⊆ euclideanBall c (b * ℓ) ∧
      (∀ x, 0 ≤ ξ (q x) ∧ ξ (q x) ≤ 1) ∧
      (∀ x ∈ euclideanClosedBall c (a * ℓ), ξ (q x) = 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient (fun y => ξ (q y)) x) ≤ 2 / ((b - a) * ℓ)) ∧
      (∫ x, vecEuclideanNorm (classicalGradient (fun y => ξ (q y)) x) ^ 2) ≤
        (4 * (volume (euclideanBall (0 : Vec d) 1)).toReal * b ^ d / (b - a) ^ 2) *
          (ℓ ^ d / ℓ ^ 2) := by
  have hmid : a * ℓ < (a + b) / 2 * ℓ :=
    mul_lt_mul_of_pos_right (by linarith only [hab]) hℓ
  have hb : 0 < b * ℓ := mul_pos (lt_trans zero_lt_one (ha.trans hab)) hℓ
  have hba : 0 < b - a := sub_pos.mpr hab
  have he : (((a + b) / 2 * ℓ) - a * ℓ)⁻¹ = 2 / ((b - a) * ℓ) := by
    rw [show (a + b) / 2 * ℓ - a * ℓ = (b - a) * ℓ / 2 by ring, inv_div]
  obtain ⟨hl, hv, h1, hs, hg⟩ := ramp_comp_capacity_bounds hq hmid
  rw [he] at hl hg
  refine ⟨ramp (a * ℓ) ((a + b) / 2 * ℓ), hl, hs.trans hout, hv, fun x hx => h1 x (hin hx), hg, ?_⟩
  refine (energy_le_of_gradient_bound c hb (hs.trans hout) hg).trans_eq ?_
  rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos c hb, mul_pow]
  field_simp
  ring

/-- Ordinary concentric-ball cutoff with explicit Lipschitz and energy constants. -/
theorem exists_ball_capacity_ramp (c : Vec d) {a b ℓ : ℝ} (ha : 1 < a) (hab : a < b)
    (hℓ : 0 < ℓ) :
    ∃ η : Vec d → ℝ,
      EucLip (2 / ((b - a) * ℓ)) η ∧
      tsupport η ⊆ euclideanBall c (b * ℓ) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ euclideanClosedBall c (a * ℓ), η x = 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient η x) ≤ 2 / ((b - a) * ℓ)) ∧
      (∫ x, vecEuclideanNorm (classicalGradient η x) ^ 2) ≤
        (4 * (volume (euclideanBall (0 : Vec d) 1)).toReal * b ^ d / (b - a) ^ 2) *
          (ℓ ^ d / ℓ ^ 2) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hb₀ : 0 < b := ha₀.trans hab
  have hq := EucLip.dist_center c
  have hin : euclideanClosedBall c (a * ℓ) ⊆ {x | vecEuclideanNorm (x - c) ≤ a * ℓ} := by
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ a * ℓ)).mp hx
  have hout : {x | vecEuclideanNorm (x - c) ≤ (a + b) / 2 * ℓ} ⊆ euclideanBall c (b * ℓ) := by
    intro x hx
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < b * ℓ)).mpr
    exact hx.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hab]) hℓ)
  obtain ⟨ξ, hξ⟩ := exists_capacity_ramp_comp c ha hab hℓ hq hin hout
  exact ⟨fun x => ξ (vecEuclideanNorm (x - c)), hξ⟩

end IsotropicDrift.Foundations.CapacityCutoff
