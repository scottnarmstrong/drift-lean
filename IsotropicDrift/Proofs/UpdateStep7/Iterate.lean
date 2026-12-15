/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.update`, Step 7: the arithmetic of the iteration (Section 11)

For the sequence `d_0 = 2 ε_n L^{-5/4}`, `d_{ν+1} = r^{4δ₁} l_ν^{-1/2} d_ν` of Section 11:
`d_k = d_0 r^{4kδ₁} (s_k/r)^{-1/2}`, and, as `∏_ν l_ν = s_{n_sub}/s_0 = L`,
`r^{4 n_sub δ₁} = r^{0.02 τ} ≤ L^{0.04}`, `d_{n_sub} ≤ 2 ε_n L^{-1.7}`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem s7_r_pos (p : ConstructionParams d) (n : ℕ) : 0 < p.S.r n := by
  unfold ScaleParameters.r
  positivity

private theorem s7_scale_pos (p : ConstructionParams d) (n ν : ℕ) : 0 < substepScale p n ν := by
  unfold substepScale
  have := s7_r_pos p n
  positivity

private theorem s7_m_step (p : ConstructionParams d) (n : ℕ) :
    (1 + p.K.tau p.α / 2) * (p.S.m n : ℝ) ≤ p.S.m (n + 1) := by
  change (1 + p.K.tau p.α / 2) * (p.S.mShifted (n + 2) : ℝ) ≤ (p.S.mShifted (n + 2 + 1) : ℝ)
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

/-- `s_0 = r_n`. -/
theorem step7_substepScale_zero (p : ConstructionParams d) (n : ℕ) :
    substepScale p n 0 = p.S.r n := by
  simp [substepScale]

/-- `s_{n_sub} = r_{n+1} = T`. -/
theorem step7_substepScale_nSub (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    substepScale p n (nSub d) = p.S.r (n + 1) := by
  have hN : 0 < nSub d := by unfold nSub; omega
  have hm := UpdateRecords.exponent_mono p.S (Nat.le_succ n)
  unfold substepScale ScaleParameters.r
  rw [Nat.mul_div_cancel_left _ hN, ← pow_add, Nat.add_sub_cancel' hm]

/-- `L_n = s_{n_sub}/s_0`. -/
theorem step7_bigL_eq (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    substepScale p n (nSub d) / substepScale p n 0 = p.S.bigL n := by
  rw [step7_substepScale_nSub hd, step7_substepScale_zero]
  rfl

/-- `d_k = d_0 (r^{4δ₁})^k (s_k/r)^{-1/2}` (Section 11). -/
theorem step7_substepD_closed (p : ConstructionParams d) (n k : ℕ) :
    substepD p n k = substepD p n 0 * (p.S.r n ^ (4 * p.K.delta1 p.α)) ^ k *
      (substepScale p n k / p.S.r n) ^ (-(1 / 2 : ℝ)) := by
  induction k with
  | zero =>
    rw [step7_substepScale_zero, div_self (s7_r_pos p n).ne']
    simp
  | succ k ih =>
    have hr := s7_r_pos p n
    have h1 := s7_scale_pos p n k
    have h2 := s7_scale_pos p n (k + 1)
    have hl : substepRatio p n k = substepScale p n (k + 1) / substepScale p n k := rfl
    have hs : substepD p n (k + 1) = p.S.r n ^ (4 * p.K.delta1 p.α) *
        substepRatio p n k ^ (-(1 / 2 : ℝ)) * substepD p n k := rfl
    rw [hs, ih, hl]
    have e : (substepScale p n (k + 1) / p.S.r n) ^ (-(1 / 2 : ℝ)) =
        (substepScale p n (k + 1) / substepScale p n k) ^ (-(1 / 2 : ℝ)) *
          (substepScale p n k / p.S.r n) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [e, pow_succ]
    ring

/-- `L ≥ r^{τ/2}` (Section 11, `m_{n+1} ≥ (1 + τ/2) m_n`). -/
theorem step7_rpow_le_bigL (p : ConstructionParams d) (n : ℕ) :
    p.S.r n ^ (p.K.tau p.α / 2) ≤ p.S.bigL n := by
  have hm := UpdateRecords.exponent_mono p.S (Nat.le_succ n)
  have hstep := s7_m_step p n
  have hL : p.S.bigL n = (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ScaleParameters.bigL, ScaleParameters.r, ScaleParameters.r,
      pow_sub₀ _ (by norm_num) hm, div_eq_mul_inv]
  have hr : p.S.r n ^ (p.K.tau p.α / 2) = (3 : ℝ) ^ ((p.S.m n : ℝ) * (p.K.tau p.α / 2)) := by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hL, hr]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub hm]
  linarith only [hstep]

/-- `r^{4 n_sub δ₁} = r^{τ/50}`. -/
theorem step7_rpow_nSub_delta1 (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    (p.S.r n ^ (4 * p.K.delta1 p.α)) ^ (nSub d) = p.S.r n ^ (p.K.tau p.α / 50) := by
  have hr := s7_r_pos p n
  have hN : (nSub d : ℝ) ≠ 0 := by
    have : 0 < nSub d := by unfold nSub; omega
    exact_mod_cast this.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  rw [DimensionalConstants.delta1]
  field_simp
  ring

/-- **`d_{n_sub} ≤ 2 ε_n L^{-1.7}`** (Section 11): `r^{4 n_sub δ₁} = r^{0.02τ} ≤ L^{0.04}` and
`∏ l_ν = L`. -/
theorem step7_substepD_nSub_le (hd : 0 < d) (p : ConstructionParams d) (n : ℕ)
    (hL : 1 ≤ p.S.bigL n) :
    substepD p n (nSub d) ≤ 2 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) := by
  have hr := s7_r_pos p n
  have hLpos : 0 < p.S.bigL n := lt_of_lt_of_le one_pos hL
  have hτ := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
  rw [step7_substepD_closed, step7_rpow_nSub_delta1 hd, step7_substepScale_nSub hd]
  have hq : p.S.r (n + 1) / p.S.r n = p.S.bigL n := rfl
  rw [hq, substepD]
  have hA : p.S.r n ^ (p.K.tau p.α / 50) ≤ p.S.bigL n ^ (1 / 25 : ℝ) := by
    have h1 := step7_rpow_le_bigL p n
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 25)
    rw [← Real.rpow_mul hr.le] at h2
    convert h2 using 2
    ring
  have hE : 0 ≤ 2 * p.S.eps n := by
    have : 0 ≤ p.S.eps n := by
      unfold ScaleParameters.eps
      exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
    linarith only [this]
  have hB : 0 ≤ p.S.bigL n ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hLpos.le _
  have hC : 0 ≤ p.S.bigL n ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hLpos.le _
  calc 2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) * p.S.r n ^ (p.K.tau p.α / 50) *
        p.S.bigL n ^ (-(1 / 2 : ℝ))
      ≤ 2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) * p.S.bigL n ^ (1 / 25 : ℝ) *
          p.S.bigL n ^ (-(1 / 2 : ℝ)) := by
        gcongr
    _ = 2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ) + 1 / 25 + -(1 / 2 : ℝ)) := by
        rw [Real.rpow_add hLpos, Real.rpow_add hLpos]
        ring
    _ ≤ 2 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hE

end IsotropicDrift.Construction

end
