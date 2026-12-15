/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.FirstVariation
public import Mathlib.Analysis.Matrix.Order
public import IsotropicDrift.Frozen.Defs.Mat2
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The field identities in one realization

The paper, Section 10 (`e.field`).
The adjoint gradient is half the difference of the first component of the minimizer
and the second component of its image under the doubled coefficient.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

theorem symmPart_transpose_eq (m : PDE.Mat d) : PDE.symmPart mᵀ = PDE.symmPart m := by
  ext i j
  simp [PDE.symmPart, add_comm]

/-- On the positive cone the squared norm of the weighted gradient is the symmetric quadratic
form. -/
theorem vecEuclideanNorm_sq_sqrt_mulVec {S : PDE.Mat d} (hS : S.PosSemidef) (v : PDE.Vec d) :
    PDE.vecEuclideanNorm (CFC.sqrt S *ᵥ v) ^ 2 = v ⬝ᵥ (S *ᵥ v) := by
  have hps : (CFC.sqrt S).PosSemidef := by
    simpa only [sub_zero] using Matrix.le_iff.mp (CFC.sqrt_nonneg S)
  have hsym : (CFC.sqrt S)ᵀ = CFC.sqrt S := Matrix.isHermitian_iff_isSymm.mp hps.isHermitian
  have hsq := CFC.sqrt_mul_sqrt_self S (Matrix.le_iff.mpr (by simpa using hS))
  rw [PDE.vecEuclideanNorm_sq]
  change (CFC.sqrt S *ᵥ v) ⬝ᵥ (CFC.sqrt S *ᵥ v) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, mulVec_mulVec, hsq, dotProduct_comm]

theorem EllipticOn.symmPart_posSemidef_ae (h : EllipticOn U c μ M) :
    ∀ᵐ x ∂volume.restrict U, (PDE.symmPart (c x)).PosSemidef := by
  filter_upwards [h.elliptic] with x hx
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (PDE.matTranspose_symmPart (c x))) fun v => ?_
  rw [star_trivial]
  exact (mul_nonneg h.pos.le (PDE.vecNormSq_nonneg v)).trans (hx v)

private theorem blockMatrix_mulVec_inr (m : PDE.Mat d) (a b : PDE.Vec d) (i : Fin d) :
    (blockMatrix m *ᵥ Sum.elim a b) (Sum.inr i) = cgTheta m a b i := by
  rw [blockMatrix, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, ← mulVec_mulVec, cgTheta, mulVec_sub]
  exact congrFun (neg_add_eq_sub _ _) i

/-- The normalized mean of the adjoint gradient in the minimizing pair. This is the
realization-wise statement used in Section 10. -/
theorem minimizer_adjoint_average (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    (h : EllipticOn U c μ M) {A : Mat2 d} (hA : IsCoarseGrained U c A)
    (p q : PDE.Vec d) (φ : PDE.H10Function U) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (u v : PDE.H1Function U)
    (hmin : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
      ⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))))
    (hpot : ∀ᵐ x ∂ volume.restrict U, p + φ.toH1Function.grad x = u.grad x + v.grad x)
    (hflux : ∀ᵐ x ∂ volume.restrict U, q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x)
    (i : Fin d) :
    (⨍ x in U, v.grad x i) = (p i - (A *ᵥ Sum.elim p q) (Sum.inr i)) / 2 := by
  classical
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  obtain ⟨ψ, hψ⟩ := exists_h10_zero hU
  have h0 : IsSolenoidalZero U (fun _ => (0 : PDE.Vec d)) :=
    ⟨fun _ => by simp, fun _ => by simp [PDE.vecDot]⟩
  let e : PDE.Vec d := Pi.single i 1
  have hfv := coarseGrained_firstVariation hUb h hA p q 0 e φ ψ hg h0 hmin
  simp only [hψ, add_zero] at hfv
  have hsingle : Sum.elim (0 : PDE.Vec d) e = Pi.single (Sum.inr i) 1 := by
    ext α
    cases α <;> simp [e, Pi.single_apply]
  rw [hsingle] at hfv
  let X := fun x => Sum.elim (p + φ.toH1Function.grad x) (q + g x)
  have hfst : ∀ᵐ x ∂volume.restrict U,
      X x ⬝ᵥ (blockMatrix (c x) *ᵥ Pi.single (Sum.inr i) 1) =
        p i + φ.toH1Function.grad x i - 2 * v.grad x i := by
    filter_upwards [hpot, hflux, h.elliptic] with x hp hq hx
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_blockMatrix (c x)).eq,
      dotProduct_single, mul_one]
    change (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))
      (Sum.inr i) = _
    rw [blockMatrix_mulVec_inr]
    have hh := congrFun (sub_cgTheta_eq (c x) (isUnit_det_symmPart h.pos hx) (u.grad x) (v.grad x)) i
    rw [← hp, ← hq] at hh
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
    linarith only [hh]
  have hE : Sum.elim p q ⬝ᵥ (A *ᵥ Pi.single (Sum.inr i) 1) =
      (A *ᵥ Sum.elim p q) (Sum.inr i) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.1.eq, dotProduct_single, mul_one]
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  rw [hE, setAverage_eq, smul_eq_mul, integral_congr_ae hfst] at hfv
  have hφ : Integrable (fun x => φ.toH1Function.grad x i) (volume.restrict U) :=
    (φ.toH1Function.gradMemL2 i).integrable (by norm_num)
  have hv : Integrable (fun x => v.grad x i) (volume.restrict U) :=
    (v.gradMemL2 i).integrable (by norm_num)
  have hconst : Integrable (fun _ : PDE.Vec d => p i) (volume.restrict U) := integrable_const _
  have hlin : (∫ x in U, p i + φ.toH1Function.grad x i - 2 * v.grad x i) =
      volume.real U * p i - 2 * (∫ x in U, v.grad x i) := by
    calc
      _ = (∫ x in U, p i + φ.toH1Function.grad x i) - ∫ x in U, 2 * v.grad x i := by
        simpa only [Pi.add_apply] using integral_sub (hconst.add hφ) (hv.const_mul 2)
      _ = _ := by
        rw [integral_add hconst hφ, integral_const, measureReal_restrict_apply_univ,
          setIntegral_grad_h10_eq_zero hUb φ i, integral_const_mul, smul_eq_mul, add_zero]
  rw [hlin] at hfv
  rw [setAverage_eq, smul_eq_mul]
  have hcancel : (volume.real U)⁻¹ * (volume.real U * p i) = p i := by
    rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [mul_sub, hcancel] at hfv
  linarith only [hfv]

end IsotropicDrift.Foundations

end
