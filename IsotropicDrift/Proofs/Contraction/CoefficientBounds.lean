/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
public import IsotropicDrift.Foundations.SobolevAdapt.Ellipticity
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Foundations.LABlocks.Spectral
import IsotropicDrift.Foundations.LABlocks.Quadratic
import Mathlib.Analysis.Matrix.Normed
import IsotropicDrift.Foundations.ContractionClaim.Weights

/-! # Constant-coefficient trials for the unperforated Claim

The ellipticity hypotheses give the norm control and the constant solenoidal
trial of Section 10.
-/

public section

open PDE MeasureTheory Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Proofs.Contraction

open Foundations
open Foundations.SobolevAdapt

variable {d : ℕ}

/-- Ellipticity in the symmetric/skew form used by the constant trials. -/
theorem ellipticMatrix_sk_bounds {a : Mat d} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (h : IsEllipticMatrix 1 (1 + c₀) a) :
    1 ≤ symmPart a ∧ symmPart a + (skewPart a)ᵀ * (symmPart a)⁻¹ * skewPart a ≤
      (1 + c₀) • 1 := by
  have he := (isManuscriptEllipticMatrix_iff one_pos (by linarith only [hc₀])).mpr h
  obtain ⟨hl, hu⟩ := he
  change (PDE.symmPart a - (1 : ℝ) • 1).PosSemidef at hl
  change ((1 + c₀) • 1 -
    (PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a)).PosSemidef at hu
  rw [one_smul] at hl
  exact ⟨Matrix.le_iff.mpr hl, Matrix.le_iff.mpr hu⟩

/-- Restricted ellipticity in the form used by the coarse-graining lemmas. -/
theorem ellipticOn_of_ae_ellipticMatrix {U : Set (Vec d)} {a : CoeffField d} {c₀ : ℝ}
    (ha : Measurable a) (he : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix 1 (1 + c₀) (a x)) :
    EllipticOn U a 1 (1 + c₀) := by
  refine ⟨ha.aestronglyMeasurable, one_pos, he.mono fun x hx ξ => ?_, he.mono fun x hx ξ => ?_⟩
  · exact vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix hx ξ
  · rw [vecDot_symmPart_matVecMul]
    exact hx.coercive ξ

private theorem symmPart_le_of_sk {a : Mat d} {c₀ : ℝ} (hs : 1 ≤ symmPart a)
    (h : symmPart a + (skewPart a)ᵀ * (symmPart a)⁻¹ * skewPart a ≤ (1 + c₀) • 1) :
    symmPart a ≤ (1 + c₀) • 1 := by
  have hS : (symmPart a).PosDef := by
    have hEq : symmPart a = 1 + (symmPart a - 1) := by abel
    rw [hEq]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hs)
  refine le_trans ?_ h
  rw [Matrix.le_iff]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.inv.posSemidef.conjTranspose_mul_mul_same (skewPart a)

/-- A symmetric positive matrix above the identity has inverse below it. -/
theorem nonsingInv_le_one_of_one_le {s : Mat d} (hs : 1 ≤ s) : s⁻¹ ≤ 1 := by
  have hpd : s.PosDef := by
    rw [show s = 1 + (s - 1) by abel]
    exact PosDef.one.add_posSemidef (Matrix.le_iff.mp hs)
  rw [← one_smul ℝ (1 : Mat d)]
  apply le_smul_one_of_dot_mulVec_le hpd.inv.isHermitian
  intro q
  let w := s⁻¹ *ᵥ q
  have hsw : s *ᵥ w = q := by
    dsimp only [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
      one_mulVec]
  have hlow : w ⬝ᵥ w ≤ w ⬝ᵥ q := by
    rw [← hsw]
    simpa only [one_mulVec] using dot_mulVec_le_of_le hs w
  have hn : 0 ≤ (q - w) ⬝ᵥ (q - w) := dot_self_nonneg' _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w q] at hn
  rw [dotProduct_comm w q] at hlow
  change q ⬝ᵥ w ≤ 1 * (q ⬝ᵥ q)
  linarith only [hn, hlow]

/-- Quadratic bound on the current trial for a single coefficient matrix. -/
theorem ellipticNormalizer_sub_one_bound {a : Mat d} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (ha : IsEllipticMatrix 1 (1 + c₀) a) :
    MatOpNormLE (ellipticNormalizer a - 1) c₀ := by
  obtain ⟨hS, hsk⟩ := ellipticMatrix_sk_bounds hc₀ ha
  have hSpos := symmPart_posDef_of_one_le (fun ξ => by simpa only [one_mul] using ha.coercive ξ)
  let T := CFC.sqrt ((symmPart a)⁻¹)
  have hTpos : T.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hT := hTpos.isHermitian
  have hsq : T * T = (symmPart a)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hSpos.inv.posSemidef.nonneg
  have hlower := inv_smul_one_le_inv hSpos (symmPart_le_of_sk hS hsk)
  have hupper := nonsingInv_le_one_of_one_le hS
  have hsmall : 0 ≤ 1 - c₀ := sub_nonneg.mpr hc₁
  have hinv : 1 - c₀ ≤ (1 + c₀)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith only [hc₀] : 0 < 1 + c₀)]
    nlinarith only [sq_nonneg c₀]
  have hscalar : (1 - c₀) ^ 2 ≤ (1 + c₀)⁻¹ :=
    (by rw [sq]; exact mul_le_of_le_one_right hsmall (by linarith only [hc₀]) :
      (1 - c₀) ^ 2 ≤ 1 - c₀).trans hinv
  have heigen (i : Fin d) : (1 - c₀) ^ 2 ≤ (hT.eigenvalues i) ^ 2 ∧
      (hT.eigenvalues i) ^ 2 ≤ 1 := by
    let v : Vec d := ⇑(hT.eigenvectorBasis i)
    have hv : v ≠ 0 := by
      intro hv
      apply (hT.eigenvectorBasis.orthonormal.ne_zero i)
      ext j
      exact congrFun hv j
    have hvpos : 0 < v ⬝ᵥ v := by
      have hex : ∃ j, v j ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      obtain ⟨j, hj⟩ := hex
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have hvT : T *ᵥ v = hT.eigenvalues i • v := hT.mulVec_eigenvectorBasis i
    have heq : v ⬝ᵥ ((symmPart a)⁻¹ *ᵥ v) = (hT.eigenvalues i) ^ 2 * (v ⬝ᵥ v) := by
      rw [← hsq, ← mulVec_mulVec, hvT, mulVec_smul, hvT, smul_smul,
        dotProduct_smul, smul_eq_mul, ← sq]
    have hl := dot_mulVec_ge_of_smul_one_le hlower v
    have hu := dot_mulVec_le_of_le hupper v
    rw [heq] at hl hu
    rw [one_mulVec] at hu
    have hu' : hT.eigenvalues i ^ 2 * (v ⬝ᵥ v) ≤ 1 * (v ⬝ᵥ v) := by
      rwa [one_mul]
    exact ⟨hscalar.trans (le_of_mul_le_mul_right hl hvpos),
      le_of_mul_le_mul_right hu' hvpos⟩
  have heq : ellipticNormalizer a = T := hSpos.posSemidef.inv_sqrt
  rw [heq]
  apply opNormLE_sub_one_of_loewner hT hc₀
  · exact (smul_one_le_iff_eigenvalues hT _).mpr fun i =>
      (sq_le_sq₀ hsmall (hTpos.eigenvalues_nonneg i)).mp (heigen i).1
  · apply (le_smul_one_iff_eigenvalues hT _).mpr
    intro i
    have hi : hT.eigenvalues i ≤ 1 := (sq_le_sq₀ (hTpos.eigenvalues_nonneg i) zero_le_one).mp
      (by simpa only [one_pow] using (heigen i).2)
    linarith only [hi, hc₀]

/-- The constant current (J^a=a) in Section 10, with the normalized error
bounded by (c_0^2 |a|^2). -/
theorem exists_constant_current {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {c : CoeffField d} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hcm : Measurable c)
    (hc : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix 1 (1 + c₀) (c x)) (a : Vec d) :
    ∃ J : Vec d → Vec d, IsSolenoidalZero U (fun x => J x - a) ∧
      (⨍ x in U, vecEuclideanNorm (ellipticNormalizer (c x) *ᵥ J x - a) ^ 2) ≤
        c₀ ^ 2 * vecEuclideanNorm a ^ 2 := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  let B := c₀ ^ 2 * vecEuclideanNorm a ^ 2
  let f := fun x => vecEuclideanNorm (ellipticNormalizer (c x) *ᵥ a - a) ^ 2
  have hb : ∀ᵐ x ∂volume.restrict U, f x ≤ B := hc.mono fun x hx => by
    have hp := ellipticNormalizer_sub_one_bound hc₀ hc₁ hx a
    change vecEuclideanNorm ((ellipticNormalizer (c x) - 1) *ᵥ a) ≤
      c₀ * vecEuclideanNorm a at hp
    rw [sub_mulVec, one_mulVec] at hp
    simpa only [f, B, mul_pow] using pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hp 2
  have hf : Integrable f (volume.restrict U) := by
    have hJ : MemVectorL2On U (fun _ => a) := fun _ => memLp_const _
    have hF := Foundations.ContractionClaim.memVectorL2On_ellipticNormalizer_mulVec
      (ellipticOn_of_ae_ellipticMatrix hcm hc) hJ
    have hDiff : MemVectorL2On U (fun x => ellipticNormalizer (c x) *ᵥ a - a) :=
      fun i => MemLp.sub (hF i) (hJ i)
    change IntegrableOn f U
    simpa only [f, vecEuclideanNorm_sq] using integrableOn_vecNormSq_of_memVectorL2On hDiff
  refine ⟨fun _ => a, ?_, ?_⟩
  · simp only [sub_self]
    exact ⟨fun _ => MemLp.zero, fun ψ => by simp [vecDot]⟩
  · change (⨍ x in U, f x) ≤ B
    have hmono : (⨍ x in U, f x) ≤ ⨍ _x in U, B := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (integral_mono_ae hf (integrable_const B) hb)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
    rwa [setAverage_const (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne] at hmono

end IsotropicDrift.Proofs.Contraction

end
