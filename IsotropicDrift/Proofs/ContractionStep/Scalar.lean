/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import Mathlib.Analysis.Complex.Exponential

/-! # The scalar estimates in Step 2 (Section 10) -/

public section

open Matrix

namespace IsotropicDrift.Construction

open Foundations (SwapBound cgSwap_mulVec)

variable {d : ℕ}

private theorem diag_upper {X Y : Mat2 d} (h : LoewnerLE X Y) (i : Fin d ⊕ Fin d) :
    X i i ≤ Y i i := by
  classical
  simpa using h (Pi.single i 1)

/-- The opposite unit loads in the swap bound give the lower diagonal bounds
at the balanced reference scalar. The mean upper bound at the old reference
scalar then controls both ratios of the reference scalars. -/
theorem reference_ratios_le_of_swapBound (hd : 0 < d) {X : Mat2 d} {σ σ' x : ℝ}
    (hσ : 0 < σ) (href : IsReferenceScalar X σ') (hswap : SwapBound X)
    (hX : LoewnerLE X ((1 + x) • bSigma σ)) :
    σ' / σ ≤ 1 + x ∧ σ / σ' ≤ 1 + x := by
  classical
  obtain ⟨a, b, ha, hb, hA, hB, rfl⟩ := href
  let σ' := Real.sqrt (a / b)
  have hσ' : 0 < σ' := Real.sqrt_pos.mpr (div_pos ha hb)
  have hσsq : σ' ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  let i : Fin d := ⟨0, hd⟩
  have haeq : X (Sum.inl i) (Sum.inl i) = a := by
    simpa only [toBlocks₁₁, submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one]
      using congrFun (congrFun hA i) i
  have hbeq : X (Sum.inr i) (Sum.inr i) = b := by
    simpa only [toBlocks₂₂, submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one]
      using congrFun (congrFun hB i) i
  have hab : 1 ≤ a * b := by
    have h := hswap (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1)
    rw [cgSwap_mulVec] at h
    simpa [haeq, hbeq] using h
  have ha' : σ' ≤ a := by
    apply (sq_le_sq₀ hσ'.le ha.le).mp
    rw [hσsq, div_le_iff₀ hb, pow_two, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hab ha.le
  have hb' : (σ')⁻¹ ≤ b := by
    apply (sq_le_sq₀ (inv_nonneg.mpr hσ'.le) hb.le).mp
    rw [inv_pow, hσsq, inv_div, div_le_iff₀ ha, pow_two]
    simpa only [mul_one, mul_assoc, mul_comm b a] using mul_le_mul_of_nonneg_left hab hb.le
  have hA' := diag_upper hX (Sum.inl i)
  have hB' := diag_upper hX (Sum.inr i)
  simp only [haeq, hbeq, bSigma, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, smul_eq_mul,
    one_apply_eq, mul_one] at hA' hB'
  refine ⟨(div_le_iff₀ hσ).mpr (ha'.trans hA'), ?_⟩
  calc
    σ / σ' = σ * (σ')⁻¹ := div_eq_mul_inv ..
    _ ≤ σ * ((1 + x) * σ⁻¹) := mul_le_mul_of_nonneg_left (hb'.trans hB') hσ.le
    _ = 1 + x := by rw [mul_comm σ, mul_assoc, inv_mul_cancel₀ hσ.ne', mul_one]

/-- Convert the two bounds on the ratios into the logarithmic increment in
Section 10. -/
theorem abs_log_div_le_of_ratios {σ σ' x : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hf : σ' / σ ≤ 1 + x) (hb : σ / σ' ≤ 1 + x) :
    |Real.log (σ' / σ)| ≤ x := by
  have hforward := Real.log_le_sub_one_of_pos (div_pos hσ' hσ)
  have hback := Real.log_le_sub_one_of_pos (div_pos hσ hσ')
  rw [← inv_div, Real.log_inv, inv_div] at hback
  exact abs_le.mpr ⟨by linarith only [hb, hback], by linarith only [hf, hforward]⟩

/-- Sum the stage increments as in Section 10 using the tolerance ratio from
Appendix A. The initial scalar is in the interval proved at stage zero. -/
theorem scalar_deviation_of_log_steps {σ ε : ℕ → ℝ} {c₀ cEff : ℝ} (n : ℕ)
    (hσ : ∀ j ≤ n + 1, 0 < σ j)
    (hzero : 1 ≤ σ 0 ∧ σ 0 ≤ 1 + c₀)
    (hstep : ∀ j ≤ n, |Real.log (σ (j + 1) / σ j)| ≤ 2 * ε j)
    (hε : ∀ j ≤ n, ε (j + 1) ≤ ε j / 4 ∧ 0 ≤ ε (j + 1))
    (hε₀ : ε 0 ≤ cEff / 8)
    (hc : c₀ ≤ cEff ^ 2 / 64) (hcEff : 0 < cEff) (hcEff' : cEff ≤ 1 / 16) :
    |σ (n + 1) - 1| ≤ cEff := by
  have hlog₀ : |Real.log (σ 0)| ≤ c₀ := by
    rw [abs_of_nonneg (Real.log_nonneg hzero.1)]
    have h := Real.log_le_sub_one_of_pos (hσ 0 (by omega))
    linarith only [h, hzero.2]
  have hs : ∀ j ≤ n + 1, |Real.log (σ j)| ≤ c₀ + 8 / 3 * (ε 0 - ε j) := by
    intro j
    induction j with
    | zero => simpa only [sub_self, mul_zero, add_zero] using fun _ => hlog₀
    | succ j ih =>
        intro hj
        have hj' : j ≤ n := by omega
        have h := hstep j hj'
        rw [Real.log_div (hσ _ hj).ne' (hσ _ (by omega)).ne'] at h
        have hsum := abs_add_le (Real.log (σ (j + 1)) - Real.log (σ j)) (Real.log (σ j))
        rw [sub_add_cancel] at hsum
        linarith only [h, hsum, ih (by omega), (hε j hj').1]
  have hc' : cEff ^ 2 ≤ cEff := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (hcEff'.trans (by norm_num : (1 / 16 : ℝ) ≤ 1)) hcEff.le
  have hfinal : |Real.log (σ (n + 1))| ≤ cEff / 2 := by
    linarith only [hs (n + 1) le_rfl, (hε n le_rfl).2, hε₀, hc, hc', hcEff.le]
  have h := Real.abs_exp_sub_one_le (hfinal.trans (by linarith only [hcEff']))
  rw [Real.exp_log (hσ _ le_rfl)] at h
  linarith only [h, hfinal]

end IsotropicDrift.Construction
