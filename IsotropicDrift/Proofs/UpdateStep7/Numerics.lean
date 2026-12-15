/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.update`, Step 7: the scale inequalities (Section 11)

The inequalities between the powers of `r = r_n` used in the passing condition.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The side `R_{ν-1}` of the cube on which the incoming bound at `ν` is asserted
(Section 11): `R_{ν-1}` for `ν ≥ 1` and `R_{-1} = R_0 + 20 s_1` for `ν = 0`. -/
@[expose] noncomputable def step7IncomingSide (p : ConstructionParams d) (n ν : ℕ) : ℝ :=
  if ν = 0 then workSide p n 0 + 20 * substepScale p n 1 else workSide p n (ν - 1)

end IsotropicDrift.Construction

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

/-- `1 - α + 5δ₁ ≤ -15 τ`. -/
theorem exponent_le (hd : 3 ≤ d) (p : ConstructionParams d) :
    1 - p.α + 5 * p.K.delta1 p.α ≤ -(15 * p.K.tau p.α) := by
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hτα : 16 * p.K.tau p.α ≤ p.α - 1 := (p.K.tau_bounds (α := p.α)).2
  have hδ : p.K.delta1 p.α ≤ p.K.tau p.α / 6000 := by
    rw [p.K.delta1_eq]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd'])
  linarith only [hτα, hδ, hτ]

/-- **The passing numerics** (Section 11): `2 d C_b η r^{1-α+5δ₁} ≤ 9·10⁻⁶ r^{-1.9τ} ε_n` once
`2 d C_b ≤ 9·10⁻¹⁰ r^{12 τ}` and `η ≤ 1`. -/
theorem pass_numeric (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ)
    (hη : p.η ≤ 1) (hbase : 2 * d * p.E.cDrift ≤ 9 / 10 ^ 10 * p.S.r n ^ (12 * p.K.tau p.α)) :
    2 * d * p.E.cDrift * p.η * p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
      9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hr : 0 < p.S.r n := zero_lt_one.trans_le hr1
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC := p.E.cDrift_pos
  set r := p.S.r n with hrdef
  set τ := p.K.tau p.α with hτdef
  have h1 : r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤ r ^ (-(15 * τ)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (exponent_le hd p)
  have h2 : 2 * d * p.E.cDrift * p.η * r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
      2 * d * p.E.cDrift * r ^ (-(15 * τ)) := by
    calc _ ≤ 2 * d * p.E.cDrift * 1 * r ^ (1 - p.α + 5 * p.K.delta1 p.α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (by positivity))
            (Real.rpow_nonneg hr.le _)
      _ ≤ 2 * d * p.E.cDrift * 1 * r ^ (-(15 * τ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  refine h2.trans ?_
  have h3 : 2 * d * p.E.cDrift * r ^ (-(15 * τ)) ≤
      9 / 10 ^ 10 * r ^ (12 * τ) * r ^ (-(15 * τ)) :=
    mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hr.le _)
  refine h3.trans ?_
  have h4 : r ^ (12 * τ) * r ^ (-(15 * τ)) = r ^ (-(3 * τ)) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h5 : r ^ (-(3 * τ)) ≤ r ^ (-(1.9 * τ) + -τ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have h6 : r ^ (-(1.9 * τ) + -τ) = r ^ (-(1.9 * τ)) * r ^ (-τ) := Real.rpow_add hr _ _
  unfold ScaleParameters.eps
  rw [← hrdef, ← hτdef]
  calc 9 / 10 ^ 10 * r ^ (12 * τ) * r ^ (-(15 * τ)) = 9 / 10 ^ 10 * (r ^ (12 * τ) * r ^ (-(15 * τ))) := by
        ring
    _ = 9 / 10 ^ 10 * r ^ (-(3 * τ)) := by rw [h4]
    _ ≤ 9 / 10 ^ 10 * (r ^ (-(1.9 * τ)) * r ^ (-τ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); rw [← h6]; exact h5
    _ = _ := by ring

/-- `L_n ≥ 1`. -/
theorem one_le_bigL (p : ConstructionParams d) (n : ℕ) : 1 ≤ p.S.bigL n := by
  have hm := UpdateRecords.exponent_mono p.S (Nat.le_succ n)
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  unfold ScaleParameters.bigL
  rw [one_le_div hr]
  unfold ScaleParameters.r
  exact pow_le_pow_right₀ (by norm_num) hm

/-- `s_j · 3^{⌊Δ/n_sub⌋} ≤ T` for `j ≤ n_sub - 1`, `Δ = m_{n+1} - m_n`. -/
theorem substepScale_mul_le (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) {j : ℕ}
    (hj : j + 1 ≤ nSub d) :
    substepScale p n j * (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d) ≤ p.S.r (n + 1) := by
  have hN : 0 < nSub d := by unfold nSub; omega
  have hm := UpdateRecords.exponent_mono p.S (Nat.le_succ n)
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have h1 : j * Δ / nSub d + Δ / nSub d ≤ Δ := by
    calc j * Δ / nSub d + Δ / nSub d ≤ (j * Δ + Δ) / nSub d := Nat.div_add_div_le_add_div ..
      _ = (j + 1) * Δ / nSub d := by rw [add_mul, one_mul]
      _ ≤ (nSub d * Δ) / nSub d := Nat.div_le_div_right (Nat.mul_le_mul_right _ hj)
      _ = Δ := Nat.mul_div_cancel_left _ hN
  unfold substepScale ScaleParameters.r
  rw [mul_assoc, ← pow_add]
  calc (3 : ℝ) ^ p.S.m n * (3 : ℝ) ^ (j * Δ / nSub d + Δ / nSub d)
      ≤ (3 : ℝ) ^ p.S.m n * (3 : ℝ) ^ Δ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h1) (by positivity)
    _ = (3 : ℝ) ^ p.S.m (n + 1) := by rw [← pow_add, hΔ, Nat.add_sub_cancel' hm]

/-- **`R_{-1} ≤ 54 T`** (Section 11), once `3^{⌊Δ/n_sub⌋} ≥ 20 n_sub`. -/
theorem incomingSide_zero_le (hd : 0 < d) (p : ConstructionParams d) (n : ℕ)
    (hk : 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d)) :
    step7IncomingSide p n 0 ≤ 54 * p.S.r (n + 1) := by
  have hN : 10 ≤ nSub d := by unfold nSub; omega
  have hNr : (10 : ℝ) ≤ nSub d := by exact_mod_cast hN
  set k := (p.S.m (n + 1) - p.S.m n) / nSub d with hkdef
  set q : ℝ := (3 : ℝ) ^ k with hq
  have hq0 : 0 < q := by positivity
  have hbd : ∀ j, j + 1 ≤ nSub d → substepScale p n j ≤ p.S.r (n + 1) / q := fun j hj =>
    (le_div_iff₀ hq0).mpr (substepScale_mul_le hd p n hj)
  have hTpos : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hTq : p.S.r (n + 1) / q ≤ p.S.r (n + 1) / (20 * nSub d) :=
    div_le_div_of_nonneg_left hTpos.le (by positivity) hk
  have hsum : ∑ j ∈ Finset.Ico 1 (nSub d - 1), substepScale p n (j + 1) ≤
      ((nSub d : ℝ) - 2) * (p.S.r (n + 1) / (20 * nSub d)) := by
    calc ∑ j ∈ Finset.Ico 1 (nSub d - 1), substepScale p n (j + 1)
        ≤ ∑ _j ∈ Finset.Ico 1 (nSub d - 1), p.S.r (n + 1) / (20 * nSub d) :=
          Finset.sum_le_sum fun j hj => (hbd (j + 1) (by
            have := (Finset.mem_Ico.mp hj).2; omega)).trans hTq
      _ = ((Finset.Ico 1 (nSub d - 1)).card : ℝ) * (p.S.r (n + 1) / (20 * nSub d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((nSub d : ℝ) - 2) * (p.S.r (n + 1) / (20 * nSub d)) := by
          have hc : (Finset.Ico 1 (nSub d - 1)).card = nSub d - 2 := by
            rw [Nat.card_Ico]; omega
          rw [hc, Nat.cast_sub (by omega)]
          push_cast
          ring
  have h1 : substepScale p n 1 ≤ p.S.r (n + 1) / (20 * nSub d) :=
    (hbd 1 (by omega)).trans hTq
  unfold step7IncomingSide workSide
  have e1 : (1 : ℕ) ≠ nSub d := by omega
  simp only [↓reduceIte, zero_add, e1]
  have h2 : ((nSub d : ℝ) - 2) * (p.S.r (n + 1) / (20 * nSub d)) +
      p.S.r (n + 1) / (20 * nSub d) ≤ p.S.r (n + 1) / 20 := by
    have : ((nSub d : ℝ) - 2) * (p.S.r (n + 1) / (20 * nSub d)) +
        p.S.r (n + 1) / (20 * nSub d) = ((nSub d : ℝ) - 1) / nSub d * (p.S.r (n + 1) / 20) := by
      field_simp
      ring
    rw [this]
    have h3 : ((nSub d : ℝ) - 1) / nSub d ≤ 1 := by
      rw [div_le_one (by linarith only [hNr])]; linarith only
    nlinarith only [h3, hTpos]
  nlinarith only [hsum, h1, h2, hTpos]

end IsotropicDrift.Construction.UpdateStep7

end
