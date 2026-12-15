/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.Step3Scalar
public import IsotropicDrift.Proofs.ContrMean.Step4Matrix
public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionSigma
import IsotropicDrift.Foundations.Deficit.Diagonalization
import IsotropicDrift.Foundations.LABlocks.InvDominance

/-! # The deficits of `p.contraction.step`, Step 2 (Section 10)

At the new reference scalar, the means of the stage cubes lie between `(1 - z) B_σ` and
`(1 + x)² B_σ`; hence the balanced deficits satisfy `-z ≤ d^ι`, `d⁺ + d⁻ ≤ 6x`,
`t² ≤ (d⁺ + z)(d⁻ + z)` and, for the stage errors, `(t - d^ι)² ≤ 1000 ε²`. -/

public section

open Matrix
open scoped MatrixOrder

namespace IsotropicDrift.Construction.ContrMean

open Foundations

variable {d : ℕ}

theorem smul_bSigma_eq_scalarBlocks (c σ : ℝ) :
    c • (Construction.bSigma σ : Mat2 d) = scalarBlocks (c * σ) (c * σ⁻¹) 0 := by
  unfold Construction.bSigma scalarBlocks
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.fromBlocks]

/-- The scaled matrix of `Step4Matrix` is the conjugate by `B_σ^{-1/2}`. -/
theorem sM_eq_conj (σ : ℝ) (A : Mat2 d) : sM σ A = bSigmaInvSqrt σ * A * bSigmaInvSqrt σ := by
  classical
  have hdiag : (bSigmaInvSqrt σ : Mat2 d) = Matrix.diagonal (bscale σ) := by
    ext i j
    have h := congrFun (bSigmaInvSqrt_mulVec (d := d) (σ := σ) (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h
    change (bSigmaInvSqrt σ : Mat2 d) i j = sv σ (Pi.single j 1) i at h
    rw [h, Matrix.diagonal_apply]
    simp only [sv, Pi.single_apply]
    split_ifs with hij
    · rw [mul_one]
    · rw [mul_zero]
  ext i j
  rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- The Loewner lower bound at the reference scalar, in the matrix order. -/
theorem smul_one_le_conj_of_loewnerLE {σ c : ℝ} (hσ : 0 < σ) {M : Mat2 d} (hM : M.IsSymm)
    (h : LoewnerLE (c • Construction.bSigma σ) M) :
    c • (1 : Mat2 d) ≤ bSigmaInvSqrt σ * M * bSigmaInvSqrt σ := by
  rw [← sM_eq_conj, Matrix.le_iff]
  apply posSemidef_of_quadratic
  · rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one, (isSymm_sM hM).eq]
  · intro v
    have := (smul_loewnerLE_iff hσ M c).mp h v
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr this

/-- The swap bound and scalar blocks give `B_σ ≤ M` at the balanced reference `σ = √(a/b)`
(as in the proof of `t.contraction`, Section 10, used at Section 10). -/
theorem bSigma_loewnerLE_of_swapBound (hd : 0 < d) {a b μ : ℝ}
    (hPD : (scalarBlocks (d := d) a b μ).PosDef)
    (hSwap : SwapBound (scalarBlocks (d := d) a b μ)) :
    LoewnerLE (Construction.bSigma (Real.sqrt (a / b)))
      (scalarBlocks (d := d) a b μ) := by
  let i : Fin d := ⟨0, hd⟩
  have hap : 0 < a := by simpa [scalarBlocks] using (hPD.diag_pos (i := Sum.inl i))
  have hbp : 0 < b := by simpa [scalarBlocks] using (hPD.diag_pos (i := Sum.inr i))
  set σ := Real.sqrt (a / b) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (div_pos hap hbp)
  have heq : a / σ = b * σ := by
    rw [div_eq_iff hσ.ne', mul_assoc, ← sq, hσdef, Real.sq_sqrt (div_nonneg hap.le hbp.le)]
    exact (mul_div_cancel₀ _ hbp.ne').symm
  have hnorm : bSigmaInvSqrt σ * scalarBlocks (d := d) a b μ * bSigmaInvSqrt σ =
      scalarBlocks (a / σ) (b * σ) μ := by
    have h : bSigmaInvSqrt (d := d) σ = blockPow σ (-1 / 2) := by
      unfold bSigmaInvSqrt blockPow
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_neg, Real.rpow_neg hσ.le]
    rw [h, blockPow_conj hσ]
  have hM := hSwap.conj_swap_inv_le hPD hσ
  rw [hnorm, heq] at hM
  let M := scalarBlocks (d := d) (b * σ) (b * σ) μ
  have hconj : cgSwap d * M * cgSwap d = M := by
    rw [cgSwap_mul_mul]
    ext j k
    cases j <;> cases k <;> rfl
  have hcomm : cgSwap d * M = M * cgSwap d := by
    conv_rhs => rw [← hconj, Matrix.mul_assoc (cgSwap d * M), cgSwap_mul_self, Matrix.mul_one]
  have hOne : 1 ≤ M :=
    ge_one_of_ge_inv_of_commute hM.1 cgSwap_mul_self hcomm (Matrix.le_iff.mpr hM.2)
  have h1 : (1 : ℝ) • (1 : Mat2 d) ≤ sM σ (scalarBlocks (d := d) a b μ) := by
    rw [one_smul, sM_eq_conj, hnorm, heq]
    exact hOne
  have h2 : LoewnerLE ((1 : ℝ) • Construction.bSigma σ) (scalarBlocks (d := d) a b μ) := by
    refine (smul_loewnerLE_iff hσ _ 1).mpr fun v => ?_
    have h := (Matrix.le_iff.mp h1).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, dotProduct_sub, one_smul, one_mulVec] at h
    rw [one_mul]
    exact sub_nonneg.mp h
  rwa [one_smul] at h2

/-- The balanced deficits of a mean matrix between `(1 - z) B_σ` and `(1 + x)² B_σ`
(Section 10). -/
theorem deficit_step2 (hd : 0 < d) {σ a b μ x z : ℝ} (hσ : 0 < σ)
    (hPD : (scalarBlocks (d := d) a b μ).PosDef) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z)
    (hup : LoewnerLE (scalarBlocks (d := d) a b μ) ((1 + x) ^ 2 • Construction.bSigma σ))
    (hlo : LoewnerLE ((1 - z) • Construction.bSigma σ) (scalarBlocks (d := d) a b μ)) :
    (∀ ι : ℝ, ι ^ 2 = 1 → -z ≤ deficit a b μ σ ι ∧ deficit a b μ σ ι ≤ 6 * x + z) ∧
      deficit a b μ σ 1 + deficit a b μ σ (-1) ≤ 6 * x ∧
      deficitT a b σ ^ 2 ≤ (deficit a b μ σ 1 + z) * (deficit a b μ σ (-1) + z) := by
  have hscalar (c ι : ℝ) : deficit (c * σ) (c * σ⁻¹) 0 σ ι = c - 1 := by
    have := hσ.ne'
    unfold deficit
    field_simp
    ring
  have hlower (ι : ℝ) (hι : ι ^ 2 = 1) : -z ≤ deficit a b μ σ ι := by
    rw [smul_bSigma_eq_scalarBlocks] at hlo
    have h := deficit_le_of_loewnerLE hd hσ hι hlo
    rw [hscalar] at h
    linarith only [h]
  have hupper (ι : ℝ) (hι : ι ^ 2 = 1) : deficit a b μ σ ι ≤ (1 + x) ^ 2 - 1 := by
    rw [smul_bSigma_eq_scalarBlocks] at hup
    have h := deficit_le_of_loewnerLE hd hσ hι hup
    rwa [hscalar] at h
  have hsum : deficit a b μ σ 1 + deficit a b μ σ (-1) ≤ 6 * x := by
    have h1 := hupper 1 (by norm_num)
    have h2 := hupper (-1) (by norm_num)
    have hxx : x * x ≤ x := mul_le_of_le_one_right hx hx1 |>.trans le_rfl
    have e : (1 + x) ^ 2 - 1 = 2 * x + x * x := by ring
    linarith only [h1, h2, e, hxx, hx]
  have hsymm : (scalarBlocks (d := d) a b μ).IsSymm := by
    simp [Matrix.IsSymm, scalarBlocks, fromBlocks_transpose]
  obtain ⟨ht, -⟩ := balanced_deficits_matrixExcess hd hσ hPD hz
    (smul_one_le_conj_of_loewnerLE hσ hsymm hlo)
  refine ⟨fun ι hι => ⟨hlower ι hι, ?_⟩, hsum, ht⟩
  have hι' : ι = 1 ∨ ι = -1 := sq_eq_one_iff.mp hι
  rcases hι' with rfl | rfl
  · linarith only [hsum, hlower (-1) (by norm_num)]
  · linarith only [hsum, hlower 1 (by norm_num)]

/-- With the stage errors `x ≤ 2ε`, `z ≤ ε/5`, the quadratic error of the Claim is at most
`1000 ε²` (Section 10). -/
theorem deficit_step2_sq (hd : 0 < d) {σ a b μ x z ε : ℝ} (hσ : 0 < σ)
    (hPD : (scalarBlocks (d := d) a b μ).PosDef) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z)
    (hup : LoewnerLE (scalarBlocks (d := d) a b μ) ((1 + x) ^ 2 • Construction.bSigma σ))
    (hlo : LoewnerLE ((1 - z) • Construction.bSigma σ) (scalarBlocks (d := d) a b μ))
    (hxε : x ≤ 2 * ε) (hzε : z ≤ ε / 5) (ι : ℝ) (hι : ι ^ 2 = 1) :
    (deficitT a b σ - deficit a b μ σ ι) ^ 2 ≤ 1000 * ε ^ 2 := by
  obtain ⟨hb, -, ht⟩ := deficit_step2 hd hσ hPD hx hx1 hz hup hlo
  have hε : 0 ≤ ε := by linarith only [hzε, hz]
  have hp := hb 1 (by norm_num)
  have hm := hb (-1) (by norm_num)
  have hi := hb ι hι
  obtain ⟨-, hsum, -⟩ := deficit_step2 hd hσ hPD hx hx1 hz hup hlo
  have hP0 : 0 ≤ deficit a b μ σ 1 + z := by linarith only [hp.1]
  have hM0 : 0 ≤ deficit a b μ σ (-1) + z := by linarith only [hm.1]
  have hP : deficit a b μ σ 1 + z ≤ 62 / 5 * ε := by
    linarith only [hsum, hm.1, hxε, hzε]
  have hM : deficit a b μ σ (-1) + z ≤ 62 / 5 * ε := by
    linarith only [hsum, hp.1, hxε, hzε]
  have hprod := mul_le_mul hP hM hM0 (by positivity)
  have hD : |deficit a b μ σ ι| ≤ 61 / 5 * ε := by
    rw [abs_le]
    exact ⟨by linarith only [hi.1, hzε, hε], by linarith only [hi.2, hxε, hzε]⟩
  have hDsq : deficit a b μ σ ι ^ 2 ≤ (61 / 5 * ε) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : (deficitT a b σ - deficit a b μ σ ι) ^ 2 ≤
      2 * deficitT a b σ ^ 2 + 2 * deficit a b μ σ ι ^ 2 := by
    nlinarith only [sq_nonneg (deficitT a b σ + deficit a b μ σ ι)]
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg _
  nlinarith only [h2, ht, hprod, hDsq, hε2]

end IsotropicDrift.Construction.ContrMean

end
