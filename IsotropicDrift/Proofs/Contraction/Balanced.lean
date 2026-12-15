/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Construction.Reference
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionSigma
import IsotropicDrift.Foundations.Deficit.Diagonalization
import IsotropicDrift.Foundations.LABlocks.InvDominance

/-! # Choosing the reference scalar and reading off the deficits

The mean at the reference scale is above the identity after normalization.
Subadditivity propagates that lower bound to every smaller scale.
-/

public section

open PDE Matrix
open scoped MatrixOrder

namespace IsotropicDrift.Proofs.Contraction

open Foundations

variable {d : ℕ}

private theorem normalized_scalarBlocks {σ : ℝ} (hσ : 0 < σ) (a b μ : ℝ) :
    bSigmaInvSqrt σ * scalarBlocks (d := d) a b μ * bSigmaInvSqrt σ =
      scalarBlocks (a / σ) (b * σ) μ := by
  have heq : bSigmaInvSqrt (d := d) σ = blockPow σ (-1 / 2) := by
    unfold bSigmaInvSqrt blockPow
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_neg, Real.rpow_neg hσ.le]
  rw [heq, blockPow_conj hσ]

/-- At the balanced reference, the normalized swap inequality yields the
identity lower bound. This also locates the scalar in ([1,1+c_0]). -/
theorem reference_scalar_normalized_one_le (hd : 0 < d) {a b μ c₀ : ℝ}
    (hPD : (scalarBlocks (d := d) a b μ).PosDef) (hSwap : SwapBound (scalarBlocks (d := d) a b μ))
    (ha : a ≤ 1 + c₀) (hb : b ≤ 1) :
    let σ := Real.sqrt (a / b)
    Construction.IsReferenceScalar (scalarBlocks (d := d) a b μ) σ ∧
      1 ≤ σ ∧ σ ≤ 1 + c₀ ∧
      1 ≤ bSigmaInvSqrt σ * scalarBlocks (d := d) a b μ * bSigmaInvSqrt σ := by
  let i : Fin d := ⟨0, hd⟩
  have hap : 0 < a := by simpa [scalarBlocks] using (hPD.diag_pos (i := Sum.inl i))
  have hbp : 0 < b := by simpa [scalarBlocks] using (hPD.diag_pos (i := Sum.inr i))
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.2 (div_pos hap hbp)
  have heq : a / σ = b * σ := by
    rw [div_eq_iff hσ.ne', mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hap.le hbp.le)]
    exact (mul_div_cancel₀ _ hbp.ne').symm
  have hM := hSwap.conj_swap_inv_le hPD hσ
  rw [normalized_scalarBlocks hσ, heq] at hM ⊢
  let M := scalarBlocks (d := d) (b * σ) (b * σ) μ
  have hconj : cgSwap d * M * cgSwap d = M := by
    rw [cgSwap_mul_mul]
    ext j k
    cases j <;> cases k <;> rfl
  have hcomm : cgSwap d * M = M * cgSwap d := by
    conv_rhs => rw [← hconj, Matrix.mul_assoc (cgSwap d * M), cgSwap_mul_self, Matrix.mul_one]
  have hOne : 1 ≤ M :=
    ge_one_of_ge_inv_of_commute hM.1 cgSwap_mul_self hcomm (Matrix.le_iff.mpr hM.2)
  have hdiag : 1 ≤ b * σ := by
    have h := (Matrix.le_iff.mp hOne).diag_nonneg (i := Sum.inr i)
    simpa [M, scalarBlocks, Matrix.sub_apply] using h
  have hlo : 1 ≤ σ := hdiag.trans (mul_le_of_le_one_left hσ.le hb)
  have hhi : σ ≤ a := by
    rw [← heq] at hdiag
    simpa only [one_mul] using (le_div_iff₀ hσ).mp hdiag
  exact ⟨⟨a, b, hap, hbp, rfl, rfl, rfl⟩, hlo, hhi.trans ha, hOne⟩

/-- Normalization preserves the ordering of two coarse-grained means. -/
theorem normalized_mono {X Y : Mat2 d} {σ : ℝ} (hXY : X ≤ Y) :
    bSigmaInvSqrt σ * X * bSigmaInvSqrt σ ≤
      bSigmaInvSqrt σ * Y * bSigmaInvSqrt σ := by
  have h := (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same (bSigmaInvSqrt (d := d) σ)
  exact Matrix.le_iff.mpr (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_bSigmaInvSqrt (d := d) σ).eq, Matrix.mul_sub, Matrix.sub_mul] using h)

/-- The identities and bounds before the invocation of the Claim at Section 10. -/
theorem deficit_bounds (hd : 0 < d) {a b μ σ c₀ : ℝ}
    (hσ : 1 ≤ σ) (hσhi : σ ≤ 1 + c₀) (ha : a ≤ 1 + c₀) (hb : b ≤ 1)
    (hPD : (scalarBlocks (d := d) a b μ).PosDef)
    (hN : 1 ≤ bSigmaInvSqrt σ * scalarBlocks (d := d) a b μ * bSigmaInvSqrt σ) :
    let Dp := deficit a b μ σ 1
    let Dm := deficit a b μ σ (-1)
    0 ≤ Dp ∧ 0 ≤ Dm ∧ Dp + Dm ≤ 2 * c₀ ∧
      deficitT a b σ ^ 2 ≤ Dp * Dm ∧ matrixExcess (scalarBlocks (d := d) a b μ) σ ≤ Dp + Dm := by
  intro Dp Dm
  have hσp : 0 < σ := zero_lt_one.trans_le hσ
  have hBal := (Matrix.le_iff.mp hN).conjTranspose_mul_mul_same (balancedBasis d)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    balancedBasis_conj_normalized_sub_one hσp] at hBal
  let i : Fin d := ⟨0, hd⟩
  have hp : 0 ≤ Dp := by simpa [scalarBlocks, Dp] using (hBal.diag_nonneg (i := Sum.inl i))
  have hm : 0 ≤ Dm := by simpa [scalarBlocks, Dm] using (hBal.diag_nonneg (i := Sum.inr i))
  have hc : 0 ≤ c₀ := by linarith only [hσhi, hσ]
  have hsum : Dp + Dm ≤ 2 * c₀ := by
    have hA : a / σ ≤ 1 + c₀ := (div_le_div_of_nonneg_right ha hσp.le).trans
      (div_le_self (by linarith only [hc]) hσ)
    have hB : b * σ ≤ 1 + c₀ := (mul_le_of_le_one_left hσp.le hb).trans hσhi
    dsimp only [Dp, Dm, deficit]
    linarith only [hA, hB]
  obtain ⟨hT, hEx⟩ := balanced_deficits_matrixExcess hd hσp hPD (z := 0) le_rfl
    (by simpa only [sub_zero, one_smul] using hN)
  simp only [add_zero] at hT hEx
  rw [max_eq_left (add_nonneg hp hm)] at hEx
  exact ⟨hp, hm, hsum, hT, hEx⟩

/-- Scalar blocks of a positive-dimensional doubled matrix determine their entries. -/
theorem scalarBlocks_injective (hd : 0 < d) {a b μ a' b' μ' : ℝ}
    (h : scalarBlocks (d := d) a b μ = scalarBlocks a' b' μ') :
    a = a' ∧ b = b' ∧ μ = μ' := by
  let i : Fin d := ⟨0, hd⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [scalarBlocks] using congrArg (fun M : Mat2 d => M (Sum.inl i) (Sum.inl i)) h
  · simpa [scalarBlocks] using congrArg (fun M : Mat2 d => M (Sum.inr i) (Sum.inr i)) h
  · simpa [scalarBlocks] using congrArg (fun M : Mat2 d => M (Sum.inl i) (Sum.inr i)) h

end IsotropicDrift.Proofs.Contraction

end
