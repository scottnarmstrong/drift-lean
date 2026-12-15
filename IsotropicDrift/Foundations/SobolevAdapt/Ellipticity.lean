/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.CoefficientField
public import Homogenization.Ambient.CoefficientField
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Order.Star.Real

/-! # Nonsymmetric ellipticity

The two matrix inequalities in (A2), give the coercivity and inverse coercivity
convention used by EllipticRegularityLean.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open Matrix MeasureTheory
open PDE (Vec Mat CoeffField vecDot vecNormSq matVecMul)
open Homogenization (symmPart skewPart)

private theorem quadratic_sub_smul_one {d : ℕ} (A : Mat d) (c : ℝ) (x : Vec d) :
    star x ⬝ᵥ ((A - c • 1) *ᵥ x) = vecDot x (matVecMul A x) - c * vecNormSq x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul]
  rfl

private theorem posSemidef_sub_smul_one_iff {d : ℕ} {A : Mat d} (hA : A.IsHermitian)
    (c : ℝ) :
    (A - c • 1).PosSemidef ↔ ∀ x : Vec d, c * vecNormSq x ≤ vecDot x (matVecMul A x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have h : (A - c • 1).IsHermitian := by
    unfold Matrix.IsHermitian at *
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA]
    simp
  simp only [h, true_and, quadratic_sub_smul_one, sub_nonneg]

private theorem isHermitian_symmPart {d : ℕ} (A : Mat d) : (symmPart A).IsHermitian := by
  change (symmPart A)ᴴ = symmPart A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Homogenization.matTranspose] using
    Homogenization.matTranspose_symmPart A

private theorem symmPart_add_skewPart {d : ℕ} (A : Mat d) : symmPart A + skewPart A = A := by
  ext i j
  simp [Homogenization.symmPart, Homogenization.skewPart]
  ring

private theorem isUnit_of_coercive {d : ℕ} {lam : ℝ} {A : Mat d} (hlam : 0 < lam)
    (h : ∀ x, lam * vecNormSq x ≤ vecDot x (matVecMul A x)) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hb := h (x - y)
  change lam * vecNormSq (x - y) ≤ (x - y) ⬝ᵥ (A *ᵥ (x - y)) at hb
  rw [hzero, dotProduct_zero] at hb
  exact sub_eq_zero.mp (PDE.vecNormSq_eq_zero
    (le_antisymm (nonpos_of_mul_nonpos_right hb hlam) (PDE.vecNormSq_nonneg _)))

private theorem posDef_of_coercive_symmPart {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (A : Mat d) (h : ∀ x, lam * vecNormSq x ≤ vecDot x (matVecMul A x)) :
    (symmPart A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_symmPart A)
  intro x hx
  have hnorm : 0 < vecNormSq x :=
    lt_of_le_of_ne (PDE.vecNormSq_nonneg x) (Ne.symm (fun hzero => hx (PDE.vecNormSq_eq_zero hzero)))
  change 0 < vecDot x (matVecMul (symmPart A) x)
  rw [show vecDot x (matVecMul (symmPart A) x) = vecDot x (matVecMul A x) from
    Homogenization.vecDot_matVecMul_symmPart A x]
  exact (mul_pos hlam hnorm).trans_le (h x)

private theorem upper_matrix {d : ℕ} (A : Mat d) (hs : IsUnit (symmPart A).det) :
    A * (symmPart A)⁻¹ * Aᴴ =
      symmPart A + (skewPart A)ᵀ * (symmPart A)⁻¹ * skewPart A := by
  let s := symmPart A
  let k := skewPart A
  have hA : s + k = A := symmPart_add_skewPart A
  have hk : kᵀ = -k := Homogenization.matTranspose_skewPart A
  have hAt : Aᴴ = s - k := by
    rw [← hA, Matrix.conjTranspose_add, (isHermitian_symmPart A).eq,
      Matrix.conjTranspose_eq_transpose_of_trivial, hk, sub_eq_add_neg]
  change A * s⁻¹ * Aᴴ = s + kᵀ * s⁻¹ * k
  rw [hAt, ← hA, hk, add_mul, sub_eq_add_neg, add_mul, mul_add, mul_add,
    Matrix.mul_nonsing_inv s hs, Matrix.nonsing_inv_mul_cancel_right s k hs]
  noncomm_ring

private theorem inverse_conjugate {d : ℕ} (A : Mat d) (ha : IsUnit A.det) (c : ℝ) :
    Aᴴ * (symmPart A⁻¹ - c • 1) * A = symmPart A - c • (Aᴴ * A) := by
  have hat : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using ha
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, Homogenization.symmPart_eq_smul_add_transpose,
    Homogenization.symmPart_eq_smul_add_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, add_mul]
  change (1 / 2 : ℝ) • (Aᵀ * A⁻¹ * A + Aᵀ * (A⁻¹)ᵀ * A) -
    c • (Aᵀ * A) = (1 / 2 : ℝ) • (A + Aᵀ) - c • (Aᵀ * A)
  rw [Matrix.nonsing_inv_mul_cancel_right A Aᵀ ha, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv Aᵀ hat, one_mul, add_comm Aᵀ A]

/-- The pointwise form of the manuscript's ellipticity inequalities (A2). -/
def IsManuscriptEllipticMatrix {d : ℕ} (lam Lam : ℝ) (A : Mat d) : Prop :=
  (symmPart A - lam • 1).PosSemidef ∧
    (Lam • 1 - (symmPart A + (skewPart A)ᵀ * (symmPart A)⁻¹ * skewPart A)).PosSemidef

/-- The manuscript's nonsymmetric matrix bounds are equivalent to EllipticRegularityLean ellipticity. -/
theorem isManuscriptEllipticMatrix_iff {d : ℕ} {lam Lam : ℝ} {A : Mat d}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    IsManuscriptEllipticMatrix lam Lam A ↔ PDE.IsEllipticMatrix lam Lam A := by
  have hLam := hlam.trans_le hlamLam
  have hLower (B : Mat d) (c : ℝ) :
      (symmPart B - c • 1).PosSemidef ↔
        ∀ x : Vec d, c * vecNormSq x ≤ vecDot x (matVecMul B x) := by
    rw [posSemidef_sub_smul_one_iff (isHermitian_symmPart B)]
    exact forall_congr' fun x => by rw [show vecDot x (matVecMul (symmPart B) x) =
      vecDot x (matVecMul B x) from Homogenization.vecDot_matVecMul_symmPart B x]
  have hUpper (h : ∀ x, lam * vecNormSq x ≤ vecDot x (matVecMul A x)) :
      (Lam • 1 - (symmPart A + (skewPart A)ᵀ * (symmPart A)⁻¹ * skewPart A)).PosSemidef ↔
        (symmPart A⁻¹ - Lam⁻¹ • 1).PosSemidef := by
    have ha := isUnit_of_coercive hlam h
    have hs := posDef_of_coercive_symmPart hlam A h
    let D : Mat d := Lam • 1
    have hD : D.PosDef := Matrix.PosDef.one.smul hLam
    let : Invertible (symmPart A) := hs.isUnit.invertible
    let : Invertible D := hD.isUnit.invertible
    have hDinv : D⁻¹ = Lam⁻¹ • (1 : Mat d) :=
      by simpa using PDE.nonsing_inv_smul (A := (1 : Mat d)) Lam hLam.ne' (by simp)
    have h₁ := Matrix.PosDef.fromBlocks₁₁ Aᴴ D hs
    have h₂ := Matrix.PosDef.fromBlocks₂₂ (symmPart A) Aᴴ hD
    rw [Matrix.conjTranspose_conjTranspose] at h₁ h₂
    rw [upper_matrix A (((symmPart A).isUnit_iff_isUnit_det).mp hs.isUnit)] at h₁
    rw [hDinv, Matrix.mul_smul, Matrix.smul_mul, mul_one, ←
      inverse_conjugate A (A.isUnit_iff_isUnit_det.mp ha)] at h₂
    exact h₁.symm.trans (h₂.trans ha.posSemidef_star_left_conjugate_iff)
  constructor
  · rintro ⟨h₁, h₂⟩
    have h := (hLower A lam).mp h₁
    exact ⟨hlam, hlamLam, h, (hLower A⁻¹ Lam⁻¹).mp ((hUpper h).mp h₂)⟩
  · intro h
    exact ⟨(hLower A lam).mpr h.coercive,
      (hUpper h.coercive).mpr ((hLower A⁻¹ Lam⁻¹).mpr h.inverse_coercive)⟩

/-- Almost-everywhere (A2) on a domain, with respect to restricted Lebesgue measure. -/
theorem ae_isManuscriptEllipticMatrix_iff {d : ℕ} {lam Lam : ℝ}
    {U : Set (Vec d)} {a : CoeffField d} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    (∀ᵐ x ∂volume.restrict U, IsManuscriptEllipticMatrix lam Lam (a x)) ↔
      ∀ᵐ x ∂volume.restrict U, PDE.IsEllipticMatrix lam Lam (a x) :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun _ =>
    isManuscriptEllipticMatrix_iff hlam hlamLam)

/-- Almost-sure, almost-everywhere (A2) for random coefficient fields. -/
theorem ae_ae_isManuscriptEllipticMatrix_iff {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {lam Lam : ℝ} {U : Set (Vec d)} (μ : Measure Ω) (a : Ω → CoeffField d)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    (∀ᵐ ω ∂μ, ∀ᵐ x ∂volume.restrict U, IsManuscriptEllipticMatrix lam Lam (a ω x)) ↔
      ∀ᵐ ω ∂μ, ∀ᵐ x ∂volume.restrict U, PDE.IsEllipticMatrix lam Lam (a ω x) :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun _ =>
    ae_isManuscriptEllipticMatrix_iff hlam hlamLam)

/-- The pointwise field form, with the zero-extension measurability used by EllipticRegularityLean. -/
theorem isEllipticFieldOn_iff {d : ℕ} {lam Lam : ℝ} {U : Set (Vec d)} {a : CoeffField d}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    PDE.IsEllipticFieldOn lam Lam U a ↔
      by
        classical
        exact Measurable (fun x i j => if x ∈ U then a x i j else 0) ∧
          ∀ x ∈ U, IsManuscriptEllipticMatrix lam Lam (a x) := by
  classical
  unfold PDE.IsEllipticFieldOn
  simp only [isManuscriptEllipticMatrix_iff hlam hlamLam]

/-- Measurable (A2) data admit an a.e.-equal EllipticRegularityLean coefficient field whose
ellipticity holds pointwise on the domain. -/
theorem exists_isEllipticFieldOn_of_ae_isManuscriptEllipticMatrix
    {d : ℕ} {lam Lam : ℝ} {U : Set (Vec d)} {a : CoeffField d}
    (hU : MeasurableSet U) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (ha : ∀ i j, AEMeasurable (fun x => a x i j) (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, IsManuscriptEllipticMatrix lam Lam (a x)) :
    ∃ b : CoeffField d, PDE.IsEllipticFieldOn lam Lam U b ∧ a =ᵐ[volume.restrict U] b := by
  classical
  let μ := volume.restrict U
  let c : CoeffField d := fun x i j => (ha i j).mk (fun x => a x i j) x
  have hcae : a =ᵐ[μ] c := by
    have hc (i j : Fin d) : (fun x => a x i j) =ᵐ[μ] (fun x => c x i j) := (ha i j).ae_eq_mk
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hc i j] with x hx
    ext i j
    exact hx i j
  have hce : ∀ᵐ x ∂μ, PDE.IsEllipticMatrix lam Lam (c x) := by
    filter_upwards [hcae, (ae_isManuscriptEllipticMatrix_iff hlam hlamLam).mp h] with x hxc hx
    rwa [← hxc]
  let bad : Set (Vec d) := {x | ¬ PDE.IsEllipticMatrix lam Lam (c x)}
  have hbad : μ bad = 0 := ae_iff.mp hce
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  have hNae : ∀ᵐ x ∂μ, x ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hN0
  have hI : PDE.IsEllipticMatrix 1 1 (1 : Mat d) := by
    have hmul (x : Vec d) : matVecMul (1 : Mat d) x = x := Matrix.one_mulVec x
    have hinv : (1 : Mat d)⁻¹ = 1 := by simp
    exact ⟨zero_lt_one, le_rfl, fun x => by rw [hmul, one_mul]; rfl,
      fun x => by rw [hinv, inv_one, hmul, one_mul]; rfl⟩
  have hfallback : PDE.IsEllipticMatrix lam Lam (lam • (1 : Mat d)) := by
    have hscale : PDE.IsEllipticMatrix lam lam (lam • (1 : Mat d)) := by
      simpa only [mul_one] using PDE.isEllipticMatrix_smul hlam hI
    exact hscale.mono hlam le_rfl hlamLam
  let b : CoeffField d := fun x => if x ∈ N then lam • (1 : Mat d) else c x
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hbij : Measurable (fun x => b x i j) := by
      have he : (fun x => b x i j) =
          fun x => if x ∈ N then (lam • (1 : Mat d)) i j else c x i j := by
        funext x
        by_cases hx : x ∈ N <;> simp [b, hx]
      rw [he]
      exact Measurable.ite hNm measurable_const (ha i j).measurable_mk
    exact Measurable.ite hU hbij measurable_const
  · intro x _
    by_cases hx : x ∈ N
    · simpa only [b, ite_eq_left hx] using hfallback
    · simp only [b, ite_eq_right hx]
      exact not_not.mp (fun h => hx (hN h))
  · filter_upwards [hcae, hNae] with x hxc hxN
    exact hxc.trans (by simp only [b, ite_eq_right hxN])

end IsotropicDrift.Foundations.SobolevAdapt
