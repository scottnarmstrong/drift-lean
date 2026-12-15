/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! # Matrix lemmas for the test of `p.contraction.step`, Step 4 (Section 10)

Scaling by `B_σ^{-1/2}`, entrywise bounds from two-sided Loewner bounds, and the converse
from entrywise deviations. -/

public section

open Matrix

namespace IsotropicDrift.Construction.ContrMean

variable {d : ℕ}

/-- The diagonal of `B_σ = diag(σ Id, σ⁻¹ Id)`. -/
@[expose] noncomputable def bdiag (σ : ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => σ) (fun _ => σ⁻¹)

/-- The diagonal of `B_σ^{-1/2}`. -/
@[expose] noncomputable def bscale (σ : ℝ) (k : Fin d ⊕ Fin d) : ℝ := (Real.sqrt (bdiag σ k))⁻¹

theorem quad_bSigma (σ : ℝ) (v : Vec2 d) :
    v ⬝ᵥ bSigma σ *ᵥ v = ∑ k, bdiag σ k * v k ^ 2 := by
  have h := Foundations.dotProduct_bSigma_mulVec (d := d) σ (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at h
  rw [show v ⬝ᵥ bSigma σ *ᵥ v = v ⬝ᵥ Foundations.bSigma σ *ᵥ v from rfl, h,
    Fintype.sum_sum_type]
  simp only [bdiag, Sum.elim_inl, Sum.elim_inr, dotProduct, Function.comp_apply, sq,
    Finset.mul_sum]

theorem single_quad (N : Mat2 d) (i j : Fin d ⊕ Fin d) :
    (Pi.single i (1 : ℝ) : Fin d ⊕ Fin d → ℝ) ⬝ᵥ N *ᵥ (Pi.single j (1 : ℝ) : Fin d ⊕ Fin d → ℝ)
      = N i j := by
  classical
  simp

theorem single_dot_single (i j : Fin d ⊕ Fin d) :
    (Pi.single i (1 : ℝ) : Fin d ⊕ Fin d → ℝ) ⬝ᵥ (Pi.single j (1 : ℝ) : Fin d ⊕ Fin d → ℝ)
      = if i = j then 1 else 0 := by
  classical
  simp [dotProduct_single, Pi.single_apply, eq_comm]

/-- The entries of a symmetric matrix with `|v · N v| ≤ y |v|²` are at most `y`. -/
theorem abs_entry_le_of_quad {N : Mat2 d} (hN : N.IsSymm) {y : ℝ}
    (h : ∀ v : Vec2 d, |v ⬝ᵥ N *ᵥ v| ≤ y * (v ⬝ᵥ v)) (k l : Fin d ⊕ Fin d) : |N k l| ≤ y := by
  classical
  by_cases hkl : k = l
  · subst hkl
    have := h (Pi.single k 1)
    simp only [single_quad, single_dot_single, ↓reduceIte, mul_one] at this
    exact this
  · have hs : N l k = N k l := (congrFun (congrFun hN.eq k) l).symm ▸ rfl
    have hp := h (Pi.single k 1 + Pi.single l 1)
    have hm := h (Pi.single k 1 - Pi.single l 1)
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, single_quad, single_dot_single, hkl, Ne.symm hkl, ↓reduceIte, hs] at hp hm
    have h1 := (abs_le.mp hp)
    have h2 := (abs_le.mp hm)
    rw [abs_le]
    constructor <;> linarith

theorem bdiag_pos {σ : ℝ} (hσ : 0 < σ) (k : Fin d ⊕ Fin d) : 0 < bdiag σ k := by
  cases k <;> simp [bdiag, hσ]

theorem bscale_pos {σ : ℝ} (hσ : 0 < σ) (k : Fin d ⊕ Fin d) : 0 < bscale σ k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (bdiag_pos hσ k))

theorem bdiag_mul_bscale_sq {σ : ℝ} (hσ : 0 < σ) (k : Fin d ⊕ Fin d) :
    bdiag σ k * bscale σ k ^ 2 = 1 := by
  have h := (bdiag_pos hσ k)
  unfold bscale
  rw [inv_pow, Real.sq_sqrt h.le]
  exact mul_inv_cancel₀ h.ne'

/-- `B_σ^{-1/2} v`. -/
@[expose] noncomputable def sv (σ : ℝ) (v : Vec2 d) : Vec2 d := fun k => bscale σ k * v k

/-- `B_σ^{-1/2} A B_σ^{-1/2}`, entrywise. -/
@[expose] noncomputable def sM (σ : ℝ) (A : Mat2 d) : Mat2 d :=
  Matrix.of fun k l => bscale σ k * A k l * bscale σ l

theorem quad_sM (σ : ℝ) (A : Mat2 d) (v : Vec2 d) :
    v ⬝ᵥ sM σ A *ᵥ v = sv σ v ⬝ᵥ A *ᵥ sv σ v := by
  simp only [dotProduct, mulVec, sM, sv, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem quad_bSigma_sv {σ : ℝ} (hσ : 0 < σ) (v : Vec2 d) :
    sv σ v ⬝ᵥ bSigma σ *ᵥ sv σ v = v ⬝ᵥ v := by
  rw [quad_bSigma]
  simp only [dotProduct, sv]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := bdiag_mul_bscale_sq hσ k
  nlinarith only [this]

theorem exists_sv {σ : ℝ} (hσ : 0 < σ) (w : Vec2 d) : ∃ v, sv σ v = w :=
  ⟨fun k => w k / bscale σ k, funext fun k => by
    simp only [sv]
    exact mul_div_cancel₀ _ (bscale_pos hσ k).ne'⟩

theorem isSymm_sM {σ : ℝ} {A : Mat2 d} (hA : A.IsSymm) : (sM σ A).IsSymm := by
  ext k l
  have := congrFun (congrFun hA.eq l) k
  simp only [sM, transpose_apply, of_apply] at this ⊢
  rw [show A l k = A k l from this.symm]
  ring

theorem loewnerLE_smul_iff {σ : ℝ} (hσ : 0 < σ) (A : Mat2 d) (c : ℝ) :
    LoewnerLE A (c • bSigma σ) ↔ ∀ v : Vec2 d, v ⬝ᵥ sM σ A *ᵥ v ≤ c * (v ⬝ᵥ v) := by
  constructor
  · intro h v
    have := h (sv σ v)
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_bSigma_sv hσ, ← quad_sM] at this
  · intro h w
    obtain ⟨v, rfl⟩ := exists_sv hσ w
    have := h v
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_bSigma_sv hσ, ← quad_sM]

theorem smul_loewnerLE_iff {σ : ℝ} (hσ : 0 < σ) (A : Mat2 d) (c : ℝ) :
    LoewnerLE (c • bSigma σ) A ↔ ∀ v : Vec2 d, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ sM σ A *ᵥ v := by
  constructor
  · intro h v
    have := h (sv σ v)
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_bSigma_sv hσ, ← quad_sM] at this
  · intro h w
    obtain ⟨v, rfl⟩ := exists_sv hσ w
    have := h v
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_bSigma_sv hσ, ← quad_sM]

theorem one_sub_le_inv_one_add {y : ℝ} (hy : 0 ≤ y) : 1 - y ≤ (1 + y)⁻¹ := by
  by_cases h : 1 - y ≤ 0
  · exact h.trans (by positivity)
  · rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg y]

/-- Two-sided Loewner control by `(1 + y)^{±1} B_σ` bounds every entry of `B_σ^{-1/2} A B_σ^{-1/2}`
within `y` of the identity. -/
theorem abs_sM_sub_one_le {σ : ℝ} (hσ : 0 < σ) {A : Mat2 d} (hA : A.IsSymm) {y : ℝ} (hy : 0 ≤ y)
    (hU : LoewnerLE A ((1 + y) • bSigma σ)) (hL : LoewnerLE ((1 + y)⁻¹ • bSigma σ) A)
    (k l : Fin d ⊕ Fin d) : |sM σ A k l - (1 : Mat2 d) k l| ≤ y := by
  have hu := (loewnerLE_smul_iff hσ A _).mp hU
  have hl := (smul_loewnerLE_iff hσ A _).mp hL
  have h1 := one_sub_le_inv_one_add hy
  have := abs_entry_le_of_quad (N := sM σ A - 1) ((isSymm_sM hA).sub Matrix.isSymm_one) (y := y)
    (fun v => by
      rw [sub_mulVec, dotProduct_sub, one_mulVec, abs_le]
      have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have a1 := hu v
      have a2 := hl v
      constructor <;> nlinarith only [a1, a2, h1, hv, hy]) k l
  simpa using this

theorem abs_quad_le_of_entries {N : Mat2 d} {s : ℝ} (hs : 0 ≤ s) (hN : ∀ k l, |N k l| ≤ s)
    (v : Vec2 d) : |v ⬝ᵥ N *ᵥ v| ≤ s * (2 * d) * (v ⬝ᵥ v) := by
  have hcard : (Fintype.card (Fin d ⊕ Fin d) : ℝ) = 2 * d := by simp [two_mul]
  calc |v ⬝ᵥ N *ᵥ v| = |∑ k, ∑ l, v k * (N k l * v l)| := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ k, ∑ l, |v k| * (s * |v l|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hN k l) (abs_nonneg _))
              (abs_nonneg _)))
    _ = s * (∑ k, |v k|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ s * (Fintype.card (Fin d ⊕ Fin d) * ∑ k, |v k| ^ 2) :=
        by rw [← Finset.card_univ]; exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hs
    _ = s * (2 * d) * (v ⬝ᵥ v) := by
        have : v ⬝ᵥ v = ∑ k, |v k| ^ 2 := by simp [dotProduct, sq]
        rw [hcard, this]
        ring

/-- Entrywise deviations (in the scaled coordinates) of `A` from `E` give a Loewner bound. -/
theorem loewnerLE_of_sM_entries {σ : ℝ} (hσ : 0 < σ) {A E : Mat2 d} {η s : ℝ} (hs : 0 ≤ s)
    (hE : LoewnerLE E ((1 + η) • bSigma σ)) (h : ∀ k l, |sM σ A k l - sM σ E k l| ≤ s) :
    LoewnerLE A ((1 + η + 2 * d * s) • bSigma σ) := by
  have hE' := (loewnerLE_smul_iff hσ E _).mp hE
  refine (loewnerLE_smul_iff hσ A _).mpr fun v => ?_
  have h1 := abs_quad_le_of_entries (N := sM σ A - sM σ E) hs (fun k l => by
    simpa only [Matrix.sub_apply] using h k l) v
  rw [sub_mulVec, dotProduct_sub] at h1
  have h2 := hE' v
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h3 := (abs_le.mp h1).2
  nlinarith only [h2, h3, hv]

theorem bSigmaInvSqrt_mulVec {σ : ℝ} (v : Vec2 d) :
    bSigmaInvSqrt σ *ᵥ v = sv σ v := by
  funext k
  rcases k with i | i
  · simp [bSigmaInvSqrt, sv, bscale, bdiag, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
  · simp [bSigmaInvSqrt, sv, bscale, bdiag, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Real.sqrt_inv]

theorem excess_le_of_loewnerLE {A : Mat2 d} (hA : A.IsSymm) {σ x : ℝ}
    (hσ : 0 < σ) (hx : 0 ≤ x) (h : LoewnerLE A ((1 + x) • bSigma σ)) :
    matrixExcess A σ ≤ x := by
  apply (Foundations.matrixExcess_le_iff hA hσ hx).mpr
  apply Foundations.posSemidef_of_quadratic
  · rw [Matrix.IsSymm, transpose_sub, transpose_smul,
      (Foundations.isSymm_bSigma σ).eq, hA.eq]
  · intro v
    rw [sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h v

/-- `l.cg`(c): a coarse-grained matrix with `A ≤ (1 + x) B_σ` is also bounded below by
`(1 + x)⁻¹ B_σ`, and is symmetric. -/
theorem cg_matrix_lower_of_upper {V : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (hc : IsCGData V c) (hne : V.Nonempty) {A : Mat2 d} (hA : IsCoarseGrainedMatrix V c A)
    {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (hU : LoewnerLE A ((1 + x) • bSigma σ)) :
    A.IsSymm ∧ LoewnerLE ((1 + x)⁻¹ • bSigma σ) A := by
  obtain ⟨hVo, hVb, μ, M, hell⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hc
  have hA' := (Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA
  have hpd := Foundations.coarseGrained_posDef hVo hVb hne hell hA'
  have hsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian
  refine ⟨hsym, ?_⟩
  have hex := excess_le_of_loewnerLE hsym hσ hx hU
  have hP := (Foundations.coarseGrained_conj_inversion hVo hVb hne hell hA' hσ).2 x hex
  refine (smul_loewnerLE_iff hσ A _).mpr fun v => ?_
  have h0 := Foundations.quadratic_of_posSemidef hP v
  have e : v ⬝ᵥ (bSigmaInvSqrt σ * A * bSigmaInvSqrt σ) *ᵥ v =
      sv σ v ⬝ᵥ A *ᵥ sv σ v := by
    rw [← bSigmaInvSqrt_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, (Foundations.isSymm_bSigmaInvSqrt σ).eq]
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, e,
    ← quad_sM] at h0
  linarith only [h0]

theorem loewnerLE_trans {X Y Z : Mat2 d} (h₁ : LoewnerLE X Y) (h₂ : LoewnerLE Y Z) :
    LoewnerLE X Z := fun v => (h₁ v).trans (h₂ v)

theorem loewnerLE_smul {X Y : Mat2 d} {c : ℝ} (hc : 0 ≤ c) (h : LoewnerLE X Y) :
    LoewnerLE (c • X) (c • Y) := fun v => by
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h v) hc

/-- Change of the reference scalar in the Loewner order. -/
theorem bSigma_le_smul_bSigma {σ σ' ρ : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (h₁ : σ ≤ ρ * σ')
    (h₂ : σ' ≤ ρ * σ) : LoewnerLE (bSigma (d := d) σ) (ρ • bSigma σ') := by
  intro v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_bSigma, quad_bSigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hρ : 0 < ρ := by
    by_contra hneg
    push Not at hneg
    nlinarith only [h₁, hneg, hσ, hσ']
  have hsq : 0 ≤ v k ^ 2 := sq_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hsq
  rcases k with i | i
  · simpa [bdiag] using h₁
  · simp only [bdiag, Sum.elim_inr]
    calc σ⁻¹ = (σ' / σ) * σ'⁻¹ := by field_simp
      _ ≤ ρ * σ'⁻¹ := by
        gcongr
        exact (div_le_iff₀ hσ).mpr h₂

/-- The two-sided bound at the reference `σ` with factor `1 + x` gives the entrywise bound for
the matrix scaled by `B_{σ'}^{-1/2}`, with the factor `(1 + x) ρ` where `σ/σ', σ'/σ ≤ ρ`. -/
theorem abs_sM_sub_one_le_of_twoSided {σ σ' ρ x : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hρ : 1 ≤ ρ)
    (h₁ : σ ≤ ρ * σ') (h₂ : σ' ≤ ρ * σ) (hx : 0 ≤ x) {A : Mat2 d} (hA : A.IsSymm)
    (hU : LoewnerLE A ((1 + x) • bSigma σ)) (hL : LoewnerLE ((1 + x)⁻¹ • bSigma σ) A)
    (k l : Fin d ⊕ Fin d) : |sM σ' A k l - (1 : Mat2 d) k l| ≤ (1 + x) * ρ - 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hy : 0 ≤ (1 + x) * ρ - 1 := by nlinarith only [hρ, hx]
  have e : 1 + ((1 + x) * ρ - 1) = (1 + x) * ρ := by ring
  have hU' : LoewnerLE A ((1 + ((1 + x) * ρ - 1)) • bSigma σ') := by
    rw [e, mul_smul]
    exact loewnerLE_trans hU (loewnerLE_smul (by linarith only [hx])
      (bSigma_le_smul_bSigma hσ hσ' h₁ h₂))
  have hL' : LoewnerLE ((1 + ((1 + x) * ρ - 1))⁻¹ • bSigma σ') A := by
    rw [e, mul_inv, mul_smul]
    refine loewnerLE_trans (loewnerLE_smul (inv_nonneg.mpr (by linarith only [hx])) ?_) hL
    have := loewnerLE_smul (inv_nonneg.mpr hρ0.le) (bSigma_le_smul_bSigma (d := d) hσ' hσ h₂ h₁)
    rwa [smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul] at this
  have := abs_sM_sub_one_le hσ' hA hy hU' hL' k l
  simpa using this

end IsotropicDrift.Construction.ContrMean
