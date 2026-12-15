/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.FamilyArith
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Scale estimates for the family count (Section 11)

With `T = r_{n+1}`, `s_j = r_n 3^{⌊jΔ/N⌋}`, `Δ = m_{n+1} - m_n`, `N = n_sub = 10 d`, `j ≤ N`:
`s_j ≤ T`, `R_ν ≤ (53 + 200 d) T`, and the net parameter obeys `M ≤ 19 q²` with
`q = 3^{⌊Δ/N⌋}`, `q^{10 d} ≤ T`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem nSub_eq (d : ℕ) : nSub d = 10 * d := rfl

theorem r_mono_succ (p : ConstructionParams d) (n : ℕ) : p.S.m n ≤ p.S.m (n + 1) := by
  have ht := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
  have := (Scales.exponent_step_bounds (m₀ := p.S.mBase) ht.le (n + 2)).1
  have h : (p.S.m n : ℝ) ≤ p.S.m (n + 1) := by
    have h' : (p.S.m n : ℝ) ≤ (1 + p.K.tau p.α / 2) * (p.S.m n : ℝ) := by
      have : 0 ≤ p.K.tau p.α / 2 * (p.S.m n : ℝ) := by positivity
      linarith
    refine h'.trans ?_
    simpa only [ScaleParameters.m, mShifted_eq_exponent] using this
  exact_mod_cast h

/-- The exponent of the substep scale. -/
@[expose] noncomputable def substepExp (p : ConstructionParams d) (n j : ℕ) : ℕ :=
  j * (p.S.m (n + 1) - p.S.m n) / nSub d

theorem substepScale_eq (p : ConstructionParams d) (n j : ℕ) :
    substepScale p n j = p.S.r n * (3 : ℝ) ^ substepExp p n j := rfl

theorem r_succ_eq (p : ConstructionParams d) (n : ℕ) :
    p.S.r (n + 1) = p.S.r n * (3 : ℝ) ^ (p.S.m (n + 1) - p.S.m n) := by
  unfold ScaleParameters.r
  rw [← pow_add, Nat.add_sub_cancel' (r_mono_succ p n)]

theorem one_le_r (p : ConstructionParams d) (n : ℕ) : 1 ≤ p.S.r n := by
  unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)

theorem nSub_pos (hd : 0 < d) : 0 < nSub d := by unfold nSub; omega

theorem substepExp_le (p : ConstructionParams d) (n : ℕ) {j : ℕ} (hj : j ≤ nSub d) :
    substepExp p n j ≤ p.S.m (n + 1) - p.S.m n := by
  unfold substepExp
  exact (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hj)).trans (by simp)

theorem substepExp_mono (p : ConstructionParams d) (n : ℕ) (ν : ℕ) :
    substepExp p n ν ≤ substepExp p n (ν + 1) := by
  unfold substepExp
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ ν))

theorem substepExp_succ_le (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ) :
    substepExp p n (ν + 1) ≤ substepExp p n ν + (p.S.m (n + 1) - p.S.m n) / nSub d + 1 := by
  unfold substepExp
  have hN := nSub_pos hd
  rw [Nat.succ_mul, Nat.add_div hN]
  split_ifs <;> omega

/-- `s_j ≤ T = r_{n+1}` for `j ≤ n_sub`. -/
theorem substepScale_le_T (p : ConstructionParams d) (n : ℕ) {j : ℕ}
    (hj : j ≤ nSub d) : substepScale p n j ≤ p.S.r (n + 1) := by
  rw [substepScale_eq, r_succ_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (substepExp_le p n hj))
    (by have := one_le_r p n; linarith)

theorem one_le_substepScale (p : ConstructionParams d) (n j : ℕ) : 1 ≤ substepScale p n j := by
  rw [substepScale_eq]
  exact (one_le_r p n).trans (le_mul_of_one_le_right (by have := one_le_r p n; linarith)
    (one_le_pow₀ (by norm_num)))

/-- `R_ν ≤ (53 + 200 d) T` for `ν + 1 ≤ n_sub`. -/
theorem workSide_le (p : ConstructionParams d) (n ν : ℕ) (hν : ν + 1 ≤ nSub d) :
    workSide p n ν ≤ (53 + 200 * (d : ℝ)) * p.S.r (n + 1) := by
  have hT : 1 ≤ p.S.r (n + 1) := one_le_r p (n + 1)
  unfold workSide
  split_ifs with h
  · nlinarith [(by positivity : (0 : ℝ) ≤ d)]
  · have hsum : ∑ j ∈ Finset.Ico (ν + 1) (nSub d - 1), substepScale p n (j + 1) ≤
        (nSub d : ℝ) * p.S.r (n + 1) := by
      calc _ ≤ ∑ _j ∈ Finset.Ico (ν + 1) (nSub d - 1), p.S.r (n + 1) :=
            Finset.sum_le_sum fun j hj => substepScale_le_T p n (by
              have := (Finset.mem_Ico.mp hj).2; omega)
        _ = ((Finset.Ico (ν + 1) (nSub d - 1)).card : ℝ) * p.S.r (n + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (ν + 1) (nSub d - 1)).card ≤ nSub d)
    have hN : (nSub d : ℝ) = 10 * d := by unfold nSub; push_cast; ring
    rw [hN] at hsum
    nlinarith

/-- `q = 3^{⌊(m_{n+1} - m_n)/n_sub⌋}`. -/
@[expose] noncomputable def qBase (p : ConstructionParams d) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d)

theorem one_le_qBase (p : ConstructionParams d) (n : ℕ) : 1 ≤ qBase p n :=
  one_le_pow₀ (by norm_num)

theorem substepRatio_le (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ) :
    substepRatio p n ν ≤ 3 * qBase p n := by
  have hr : 0 < p.S.r n := by have := one_le_r p n; linarith
  unfold substepRatio
  rw [substepScale_eq, substepScale_eq, mul_div_mul_left _ _ hr.ne', div_eq_mul_inv,
    ← pow_sub₀ _ (by norm_num) (substepExp_mono p n ν)]
  have h := substepExp_succ_le hd p n ν
  calc (3 : ℝ) ^ (substepExp p n (ν + 1) - substepExp p n ν)
      ≤ 3 ^ ((p.S.m (n + 1) - p.S.m n) / nSub d + 1) :=
        pow_le_pow_right₀ (by norm_num) (by
          generalize (p.S.m (n + 1) - p.S.m n) / nSub d = k at h ⊢
          omega)
    _ = 3 * qBase p n := by rw [pow_succ, qBase]; ring

theorem substepRatio_pos (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ) :
    0 < substepRatio p n ν := by
  have := hd
  have h0 := weights_substepScale_pos p n (ν + 1)
  have h1 := weights_substepScale_pos p n ν
  unfold substepRatio
  positivity

theorem netParam_le (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ) :
    netParam p n ν ≤ 19 * qBase p n ^ 2 := by
  have hq := one_le_qBase p n
  have hl := substepRatio_le hd p n ν
  have hl0 := (substepRatio_pos hd p n ν).le
  have hceil : (⌈substepRatio p n ν ^ 2⌉₊ : ℝ) ≤ 9 * qBase p n ^ 2 := by
    have h9 : substepRatio p n ν ^ 2 ≤ 9 * qBase p n ^ 2 := by nlinarith
    have hnat : ⌈substepRatio p n ν ^ 2⌉₊ ≤ (3 * 3 ^ ((p.S.m (n + 1) - p.S.m n) / nSub d)) ^ 2 :=
      Nat.ceil_le.mpr (by
        push_cast
        have : (3 : ℝ) * 3 ^ ((p.S.m (n + 1) - p.S.m n) / nSub d) = 3 * qBase p n := rfl
        rw [this]
        nlinarith)
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    refine this.trans_eq ?_
    push_cast
    unfold qBase
    ring
  unfold netParam
  nlinarith [one_le_pow₀ (n := 2) hq]

theorem qBase_pow_le (p : ConstructionParams d) (n : ℕ) : qBase p n ^ (10 * d) ≤ p.S.r (n + 1) := by
  rw [r_succ_eq]
  unfold qBase
  rw [← pow_mul]
  have hN : 10 * d = nSub d := rfl
  rw [hN]
  refine (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)).trans ?_
  exact le_mul_of_one_le_left (by positivity) (one_le_r p n)

end IsotropicDrift.Construction

end
