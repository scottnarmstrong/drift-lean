/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.EnergyPairing
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra

/-!
# The one-cube residual term

The interior term in the bracket is at most the product of the
solution energy and the dual residual energy
(Section 11).
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {Q E : Set (Vec d)}

private theorem integrable_block_residual {B : Vec d → Mat d} {a J : Vec d → Vec d} {lam M : ℝ}
    (hB : EllipticOn Q B lam M) (ha : MemVectorL2On Q a) (hJ : MemVectorL2On Q J) :
    IntegrableOn (fun x => cgSymmNormSq (B x) (a x - cgTheta (B x) (a x) (J x))) Q := by
  have hfield : ∀ i, MemLp (fun x => Sum.elim (a x) (J x) i) 2 (volume.restrict Q) := by
    intro i
    cases i with
    | inl i => exact ha i
    | inr i => exact hJ i
  have hq := hB.integrable_pairing hfield hfield
  have hd := (integrableOn_vecDot_of_memVectorL2On ha hJ).const_mul 2
  refine (hq.sub hd).congr ?_
  filter_upwards [hB.elliptic] with x hx
  have h := blockQuad_eq_two_dot_add (B x) (isUnit_det_symmPart hB.pos hx) (a x) (J x)
  change (Sum.elim (a x) (J x) ⬝ᵥ (blockMatrix (B x) *ᵥ Sum.elim (a x) (J x))) -
    2 * (a x ⬝ᵥ J x) = _
  rw [h, add_sub_cancel_left]

/-- The first term in the bound at Section 11. The solution energy on the
integration region is left explicit so it can be enlarged to the cube. -/
theorem setIntegral_minimizer_residual_le {B : Vec d → Mat d} {a J v : Vec d → Vec d}
    {lam M eps : ℝ} (hB : EllipticOn Q B lam M) (hQ : Bornology.IsBounded Q)
    (hEQ : E ⊆ Q)
    (ha : MemVectorL2On Q a) (hJ : MemVectorL2On Q J)
    (hv : IntegrableOn (fun x => cgSymmNormSq (B x) (v x)) E)
    (heps : 0 ≤ eps)
    (havg : (⨍ x in Q, cgSymmNormSq (B x) (a x - cgTheta (B x) (a x) (J x))) ≤ 4 * eps) :
    |∫ x in E, vecDot (v x) (matVecMul (B x) (a x) - J x)| ≤
      2 * Real.sqrt eps * Real.sqrt (volume.real Q) *
        Real.sqrt (∫ x in E, cgSymmNormSq (B x) (v x)) := by
  let r := fun x => a x - cgTheta (B x) (a x) (J x)
  let D := fun x => cgSymmNormSq (B x) (r x)
  have hi : IntegrableOn D Q := integrable_block_residual hB ha hJ
  have hnonneg : ∀ᵐ x ∂volume.restrict Q, 0 ≤ D x := by
    filter_upwards [hB.elliptic] with x hx
    exact (mul_nonneg hB.pos.le (vecNormSq_nonneg _)).trans (hx (r x))
  have hI : (∫ x in E, D x) ≤ 4 * eps * volume.real Q := by
    have hmono := setIntegral_mono_set hi hnonneg (Eventually.of_forall hEQ)
    refine hmono.trans ?_
    by_cases hz : volume Q = 0
    · simp only [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, measureReal_def, hz,
        ENNReal.toReal_zero, mul_zero, le_refl]
    · have hvol := ENNReal.toReal_pos hz hQ.measure_lt_top.ne
      change (⨍ x in Q, D x) ≤ 4 * eps at havg
      rw [setAverage_eq, smul_eq_mul] at havg
      exact ((inv_mul_le_iff₀ hvol).mp havg).trans_eq (mul_comm _ _)
  have hf := ae_mono (Measure.restrict_mono_set volume hEQ) hB.elliptic
  have heq : (fun x => vecDot (v x) (matVecMul (B x) (a x) - J x)) =ᵐ[volume.restrict E]
      fun x => vecDot (v x) (matVecMul (symmPart (B x)) (r x)) := by
    filter_upwards [hf] with x hx
    rw [show matVecMul (symmPart (B x)) (r x) = matVecMul (B x) (a x) - J x from
      matVecMul_symmPart_sub_cgTheta hB.pos hx _ _]
  rw [integral_congr_ae heq]
  calc
    _ ≤ Real.sqrt (∫ x in E, cgSymmNormSq (B x) (v x)) * Real.sqrt (∫ x in E, D x) :=
      abs_setIntegral_vecDot_symmPart_le hB.pos hf hv (hi.mono_set hEQ)
    _ ≤ Real.sqrt (∫ x in E, cgSymmNormSq (B x) (v x)) * Real.sqrt (4 * eps * volume.real Q) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) heps), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      ring

end IsotropicDrift.Foundations.ConstitutiveCore
