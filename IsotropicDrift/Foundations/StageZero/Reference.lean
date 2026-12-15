/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
public import IsotropicDrift.Foundations.StageZero.CoarseBounds
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionSigma
import IsotropicDrift.Foundations.LABlocks.InvDominance
import IsotropicDrift.Foundations.LABlocks.Quadratic

/-! # Inversion at the stage-zero reference scalar -/

public section

open Matrix MeasureTheory
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

/-- The scalar-block inversion argument of Section 10, with the
diagonal bounds from the constant trials and the inversion input of l.cg(c). -/
private theorem reference_bounds {d : ℕ} (hd : 0 < d) {ξ₁ ξ₂ μ c₀ cEff : ℝ}
    (hX : (scalarBlocks (d := d) ξ₁ ξ₂ μ).PosDef)
    (hSwap : SwapBound (scalarBlocks (d := d) ξ₁ ξ₂ μ))
    (hξ₁ : ξ₁ ≤ 1 + c₀) (hξ₂ : ξ₂ ≤ 1) (hc : c₀ ≤ 2 * cEff) :
    let σ := Real.sqrt (ξ₁ / ξ₂)
    1 ≤ ξ₂⁻¹ ∧ ξ₂⁻¹ ≤ σ ∧ σ ≤ ξ₁ ∧ ξ₁ ≤ 1 + c₀ ∧ |σ - 1| ≤ c₀ ∧ c₀ ≤ 2 * cEff := by
  let i : Fin d := ⟨0, hd⟩
  have hp₁ : 0 < ξ₁ := by
    simpa [scalarBlocks, i] using (hX.diag_pos (i := Sum.inl i))
  have hp₂ : 0 < ξ₂ := by
    simpa [scalarBlocks, i] using (hX.diag_pos (i := Sum.inr i))
  let σ := Real.sqrt (ξ₁ / ξ₂)
  have hσ : 0 < σ := Real.sqrt_pos.2 (div_pos hp₁ hp₂)
  have hσsq : σ ^ 2 = ξ₁ / ξ₂ := Real.sq_sqrt (div_nonneg hp₁.le hp₂.le)
  have heq : ξ₁ / σ = ξ₂ * σ := by
    rw [div_eq_iff hσ.ne']
    calc
      ξ₁ = (ξ₁ / ξ₂) * ξ₂ := (div_mul_cancel₀ _ hp₂.ne').symm
      _ = (ξ₂ * σ) * σ := by rw [← hσsq]; ring
  have hB : bSigmaInvSqrt (d := d) σ = blockPow σ (-1 / 2) := by
    unfold bSigmaInvSqrt blockPow
    congr 2
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ.le]; congr 1; ring
    · rw [Real.sqrt_eq_rpow]; congr 1; ring
  have hM := hSwap.conj_swap_inv_le hX hσ
  rw [hB, blockPow_conj hσ, heq] at hM
  let M := scalarBlocks (d := d) (ξ₂ * σ) (ξ₂ * σ) μ
  have hconj : cgSwap d * M * cgSwap d = M := by
    rw [cgSwap_mul_mul]
    ext j k
    cases j <;> cases k <;> rfl
  have hcomm : cgSwap d * M = M * cgSwap d := by
    conv_rhs => rw [← hconj, Matrix.mul_assoc (cgSwap d * M), cgSwap_mul_self, Matrix.mul_one]
  have hOne : 1 ≤ M :=
    ge_one_of_ge_inv_of_commute hM.1 cgSwap_mul_self hcomm (Matrix.le_iff.mpr hM.2)
  have hm : 1 ≤ ξ₂ * σ := by
    have h := (Matrix.le_iff.mp hOne).diag_nonneg (i := Sum.inr i)
    simpa [M, scalarBlocks, i, Matrix.sub_apply] using h
  have hlow : ξ₂⁻¹ ≤ σ := by
    rw [← one_div, div_le_iff₀ hp₂, mul_comm]
    exact hm
  have hhigh : σ ≤ ξ₁ := by
    rw [← heq] at hm
    simpa only [one_mul] using (le_div_iff₀ hσ).mp hm
  have h₁ : 1 ≤ ξ₂⁻¹ := by
    rw [← one_div, le_div_iff₀ hp₂, one_mul]
    exact hξ₂
  have hge := h₁.trans hlow
  refine ⟨h₁, hlow, hhigh, hξ₁, ?_, hc⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith only [hhigh, hξ₁]

private theorem symm_inv_diag_le_one {d : ℕ} {s : PDE.Mat d} (hs : 1 ≤ s) (i : Fin d) :
    s⁻¹ i i ≤ 1 := by
  have hpd : s.PosDef := by
    rw [show s = 1 + (s - 1) by abel]
    exact PosDef.one.add_posSemidef (Matrix.le_iff.mp hs)
  let q : PDE.Vec d := Pi.single i 1
  let w := s⁻¹ *ᵥ q
  have hsw : s *ᵥ w = q := by
    dsimp [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
      one_mulVec]
  have hlow : w ⬝ᵥ w ≤ w ⬝ᵥ q := by
    rw [← hsw]
    simpa only [one_mulVec] using dot_mulVec_le_of_le hs w
  have hn : 0 ≤ (q - w) ⬝ᵥ (q - w) := dot_self_nonneg' _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w q] at hn
  have hq : q ⬝ᵥ w ≤ q ⬝ᵥ q := by
    rw [dotProduct_comm w q] at hlow
    linarith only [hn, hlow]
  simpa [q, w] using hq

/-- The scalar inequalities of H3 at Section 10. The scalar-block
identity for the expectation is the signed-permutation consequence in Lemma l.cg(c). -/
theorem expected_reference_bounds {d : ℕ} (hd : 0 < d) (K : DimensionalConstants d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Set (PDE.Vec d)} {a : Ω → PDE.Vec d → PDE.Mat d} {A : Ω → Mat2 d}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    (hA : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn U (a ω) μ M) ∧ IsCoarseGrained U (a ω) (A ω))
    (hint : ∀ i j, Integrable (fun ω => A ω i j) P)
    (ha : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict U, 1 ≤ PDE.symmPart (a ω x) ∧
      PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
        PDE.skewPart (a ω x) ≤ (1 + K.c0) • 1)
    {ξ₁ ξ₂ μ : ℝ} (hX : expectedMatrix A P = scalarBlocks ξ₁ ξ₂ μ) :
    let σ := Real.sqrt (ξ₁ / ξ₂)
    1 ≤ ξ₂⁻¹ ∧ ξ₂⁻¹ ≤ σ ∧ σ ≤ ξ₁ ∧ ξ₁ ≤ 1 + K.c0 ∧
      |σ - 1| ≤ K.c0 ∧ K.c0 ≤ 2 * K.cEff := by
  let i : Fin d := ⟨0, hd⟩
  have diag_bound (j : Fin d ⊕ Fin d) (b : ℝ)
      (hb : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict U, blockMatrix (a ω x) j j ≤ b) :
      expectedMatrix A P j j ≤ b := by
    have hbound : ∀ᵐ ω ∂P, A ω j j ≤ b := by
      filter_upwards [hA, hb] with ω hAw hbw
      obtain ⟨⟨_, _, hell⟩, hAw⟩ := hAw
      have h := coarse_quadratic_le_of_ae_le hU hUb hne hell hAw (Pi.single j 1)
        (hbw.mono fun x hx => by simpa using hx)
      simpa using h
    change (∫ ω, A ω j j ∂P) ≤ b
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (hint j j) (integrable_const b) hbound
  have hξ₁ : ξ₁ ≤ 1 + K.c0 := by
    have h := diag_bound (Sum.inl i) (1 + K.c0)
      (ha.mono fun ω hω => hω.mono fun x hx => by
        have he := (Matrix.le_iff.mp hx.2).diag_nonneg (i := i)
        simpa [blockMatrix, Matrix.sub_apply] using he)
    simpa [hX, scalarBlocks] using h
  have hξ₂ : ξ₂ ≤ 1 := by
    have h := diag_bound (Sum.inr i) 1 (ha.mono fun ω hω =>
      hω.mono fun x hx => symm_inv_diag_le_one hx.1 i)
    simpa [hX, scalarBlocks] using h
  obtain ⟨hSym, hNN, hSwap⟩ := expected_coarseGrained_swapBound hU hUb hne hA hint
  have hPD := hSwap.posDef hSym hNN
  rw [hX] at hPD hSwap
  have hEff : K.cEff ^ 2 ≤ K.cEff * 1 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (K.cEff_le.trans (by norm_num)) K.cEff_pos.le
  exact reference_bounds hd hPD hSwap hξ₁ hξ₂
    (by linarith only [hEff, K.c0_le_cEff, K.cEff_pos])

end IsotropicDrift.StageZero
