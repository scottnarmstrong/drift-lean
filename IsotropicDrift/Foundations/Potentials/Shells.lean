/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.RieszWeakType
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dyadic shell estimates for radial kernels

In particular (E.3) in Section 4 of an earlier version and the Green-gradient
estimate following (A.3) in Section 9 of an earlier version of the paper.
-/

public section

namespace IsotropicDrift.Foundations.Potentials

open MeasureTheory Set PDE
open scoped ENNReal

variable {d : ℕ}

private theorem mem_ball_iff {x y : Vec d} {R : ℝ} (hR : 0 < R) :
    y ∈ euclideanBall x R ↔ vecEuclideanNorm (x - y) < R := by
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, vecEuclideanNorm_sub_comm]

private theorem lintegral_shell_le (x : Vec d) {r R s : ℝ} (hr : 0 < r)
    (hs : s ≤ 0) {w : Vec d → ℝ≥0∞} (hw : AEMeasurable w volume) :
    ∫⁻ y in euclideanBall x R \ euclideanBall x r,
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s) * w y ≤
      ENNReal.ofReal (r ^ s) * ∫⁻ y in euclideanBall x R, w y := by
  calc
    _ ≤ ∫⁻ y in euclideanBall x R \ euclideanBall x r, ENNReal.ofReal (r ^ s) * w y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ((isOpen_euclideanBall x R).measurableSet.diff
          (isOpen_euclideanBall x r).measurableSet)] with y hy
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hr (le_of_not_gt (mt (mem_ball_iff hr).2 hy.2)) hs)) _
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ (hw.mono_measure Measure.restrict_le_self)]
      exact mul_le_mul_right (lintegral_mono_set sdiff_subset) _

private theorem shell_sum_le {u : ℝ} {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (hbu : b ^ u < 1) {A : ℝ≥0∞} {S : ℕ → Set (Vec d)} {w : Vec d → ℝ≥0∞}
    (hS : ∀ n, ∫⁻ y in S n, w y ≤ A * ENNReal.ofReal ((R * b ^ n) ^ u)) :
    ∫⁻ y in ⋃ n, S n, w y ≤
      (A * ENNReal.ofReal ((1 - b ^ u)⁻¹)) * ENNReal.ofReal (R ^ u) := by
  have hnonneg : 0 ≤ b ^ u := Real.rpow_nonneg hb.le _
  calc
    _ ≤ tsum (fun n => ∫⁻ y in S n, w y) := lintegral_iUnion_le S w
    _ ≤ tsum (fun n : ℕ => (A * ENNReal.ofReal (R ^ u)) * ENNReal.ofReal (b ^ u) ^ n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (hS n).trans_eq ?_
      rw [Real.mul_rpow hR.le (pow_nonneg hb.le _), ← Real.rpow_natCast b n,
        ← Real.rpow_mul hb.le, mul_comm (n : ℝ) u, Real.rpow_mul hb.le,
        Real.rpow_natCast, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ENNReal.ofReal_pow (Real.rpow_nonneg hb.le _), mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ hnonneg, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hbu)]
      ac_rfl

private theorem iUnion_shrinking_shells (x : Vec d) {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, euclideanBall x (R * (1 / 2 : ℝ) ^ n) \
      euclideanBall x (R * (1 / 2 : ℝ) ^ (n + 1))) = euclideanBall x R \ {x} := by
  have hrad (n : ℕ) : 0 < R * (1 / 2 : ℝ) ^ n := mul_pos hR (pow_pos (by norm_num) _)
  ext y
  simp only [mem_iUnion, mem_sdiff, mem_singleton_iff, mem_ball_iff hR,
    mem_ball_iff (hrad _), not_lt]
  constructor
  · rintro ⟨n, hy, hy'⟩
    refine ⟨hy.trans_le (mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))), ?_⟩
    intro heq
    subst y
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff (d := d)).mpr rfl] at hy'
    exact (not_le_of_gt (hrad _)) hy'
  · rintro ⟨hy, hne⟩
    let t := vecEuclideanNorm (x - y)
    have ht : 0 < t := lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (by
      intro heq
      exact hne (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp heq.symm)).symm)
    have hex : ∃ n : ℕ, R * (1 / 2 : ℝ) ^ n ≤ t := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ht hR) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n, by simpa only [mul_comm R] using ((lt_div_iff₀ hR).mp hn).le⟩
    have hfind := Nat.find_spec hex
    cases hn : Nat.find hex with
    | zero =>
      rw [hn, pow_zero, mul_one] at hfind
      exact (not_lt_of_ge hfind hy).elim
    | succ n =>
      refine ⟨n, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
      simpa only [hn] using hfind

private theorem iUnion_expanding_shells (x : Vec d) {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, euclideanBall x (R * (2 : ℝ) ^ (n + 1)) \
      euclideanBall x (R * (2 : ℝ) ^ n)) = (euclideanBall x R)ᶜ := by
  have hrad (n : ℕ) : 0 < R * (2 : ℝ) ^ n := mul_pos hR (pow_pos (by norm_num) _)
  ext y
  simp only [mem_iUnion, mem_sdiff, mem_compl_iff, mem_ball_iff hR, mem_ball_iff (hrad _), not_lt]
  constructor
  · rintro ⟨n, _, hy⟩
    exact (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))).trans hy
  · intro hy
    let t := vecEuclideanNorm (x - y)
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hR).mpr hy) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_, ?_⟩
    · rw [mul_comm]
      exact (div_lt_iff₀ hR).mp hn'
    · rw [mul_comm]
      exact (le_div_iff₀ hR).mp hn

/-- An inner dyadic shell sum with a power bound on the mass of every centered ball. -/
theorem lintegral_ball_rpow_mul_le (x : Vec d) {R s m : ℝ} (hR : 0 < R) (hs : s < 0)
    (hsm : 0 < s + m) {w : Vec d → ℝ≥0∞} (hw : AEMeasurable w volume)
    (A : ℝ≥0∞) (hball : ∀ r > 0, ∫⁻ y in euclideanBall x r, w y ≤ A * ENNReal.ofReal (r ^ m)) :
    ∫⁻ y in euclideanBall x R, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s) * w y ≤
      (A * ENNReal.ofReal (((1 / 2 : ℝ) ^ s) / (1 - (1 / 2 : ℝ) ^ (s + m)))) *
        ENNReal.ofReal (R ^ (s + m)) := by
  let b : ℝ := 1 / 2
  have hb : 0 < b := by norm_num [b]
  have hbu : b ^ (s + m) < 1 := Real.rpow_lt_one hb.le (by norm_num [b]) hsm
  let S := fun n : ℕ => euclideanBall x (R * b ^ n) \ euclideanBall x (R * b ^ (n + 1))
  let f := fun y => ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s) * w y
  have hpole : f x = 0 := by
    simp only [f, sub_self, (vecEuclideanNorm_eq_zero_iff (d := d)).mpr rfl,
      Real.zero_rpow hs.ne, ENNReal.ofReal_zero, zero_mul]
  have heq : ∫⁻ y in euclideanBall x R, f y = ∫⁻ y in ⋃ n, S n, f y := by
    rw [show (⋃ n, S n) = euclideanBall x R \ {x} from iUnion_shrinking_shells x hR]
    rw [← lintegral_indicator ((isOpen_euclideanBall x R).measurableSet.diff (measurableSet_singleton x)),
      ← lintegral_indicator (isOpen_euclideanBall x R).measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y = x
    · subst y
      simp [hpole]
    · by_cases hm : y ∈ euclideanBall x R <;> simp [hm, hy]
  rw [heq]
  have hsum := shell_sum_le hR hb hbu (S := S) (w := f)
      (A := A * ENNReal.ofReal (b ^ s)) (by
    intro n
    let r := R * b ^ n
    have hr : 0 < r := mul_pos hR (pow_pos hb _)
    have he : R * b ^ (n + 1) = r * b := by rw [pow_succ, mul_assoc]
    have hbound := lintegral_shell_le x (R := r) (mul_pos hr hb) hs.le hw
    rw [← he] at hbound
    refine hbound.trans ((mul_le_mul_right (hball r hr) _).trans_eq ?_)
    rw [he, Real.mul_rpow hr.le hb.le, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    rw [show ENNReal.ofReal (r ^ s) * ENNReal.ofReal (b ^ s) *
        (A * ENNReal.ofReal (r ^ m)) =
        (A * ENNReal.ofReal (b ^ s)) *
          (ENNReal.ofReal (r ^ s) * ENNReal.ofReal (r ^ m)) by ac_rfl]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr])
  refine hsum.trans_eq ?_
  rw [mul_assoc A, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), div_eq_mul_inv]

/-- An outer dyadic shell sum with a power bound on the mass of every centered ball. -/
theorem lintegral_compl_ball_rpow_mul_le (x : Vec d) {R s m : ℝ} (hR : 0 < R) (hs : s ≤ 0)
    (hsm : s + m < 0) {w : Vec d → ℝ≥0∞} (hw : AEMeasurable w volume)
    (A : ℝ≥0∞) (hball : ∀ r > 0, ∫⁻ y in euclideanBall x r, w y ≤ A * ENNReal.ofReal (r ^ m)) :
    ∫⁻ y in (euclideanBall x R)ᶜ, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s) * w y ≤
      (A * ENNReal.ofReal ((2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (s + m)))) *
        ENNReal.ofReal (R ^ (s + m)) := by
  have hbu : (2 : ℝ) ^ (s + m) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hsm
  rw [← iUnion_expanding_shells x hR]
  refine (shell_sum_le hR (by norm_num) hbu (A := A * ENNReal.ofReal ((2 : ℝ) ^ m))
    (fun n => ?_)).trans_eq ?_
  · let r := R * (2 : ℝ) ^ n
    have hr : 0 < r := mul_pos hR (pow_pos (by norm_num) _)
    have he : R * (2 : ℝ) ^ (n + 1) = r * 2 := by rw [pow_succ, mul_assoc]
    rw [he]
    refine (lintegral_shell_le x (R := r * 2) hr hs hw).trans
      ((mul_le_mul_right (hball (r * 2) (by positivity)) _).trans_eq ?_)
    rw [Real.mul_rpow hr.le (by norm_num), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    rw [show ENNReal.ofReal (r ^ s) * (A * (ENNReal.ofReal (r ^ m) * ENNReal.ofReal ((2 : ℝ) ^ m))) =
        (A * ENNReal.ofReal ((2 : ℝ) ^ m)) *
          (ENNReal.ofReal (r ^ s) * ENNReal.ofReal (r ^ m)) by ac_rfl]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  · rw [mul_assoc A, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), div_eq_mul_inv]

end IsotropicDrift.Foundations.Potentials
