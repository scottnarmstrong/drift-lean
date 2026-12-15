/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import IsotropicDrift.Foundations.CoarseGrained.Defs
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra

/-!
# The coarse-grained matrix of a scalar coefficient is `B_σ`

The paper, Definition `d.cg` and `e.excess.def` (Section 6): for the
constant coefficient `c = σ Id` on a nonempty bounded open set, `A(U; c) = B_σ`.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem symmPart_smul_one (σ : ℝ) : PDE.symmPart (σ • (1 : PDE.Mat d)) = σ • 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [PDE.symmPart]
  · simp [PDE.symmPart, h, Ne.symm h]

theorem skewPart_smul_one (σ : ℝ) : PDE.skewPart (σ • (1 : PDE.Mat d)) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [PDE.skewPart]
  · simp [PDE.skewPart, h, Ne.symm h]

/-- The block matrix of a scalar coefficient is `B_σ`. -/
theorem blockMatrix_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    blockMatrix (σ • (1 : PDE.Mat d)) = bSigma σ := by
  have hinv : (σ • (1 : PDE.Mat d))⁻¹ = σ⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hσ, one_smul]
  unfold blockMatrix bSigma
  rw [symmPart_smul_one, skewPart_smul_one, hinv]
  simp

theorem dotProduct_bSigma_mulVec (σ : ℝ) (a b : PDE.Vec d) :
    Sum.elim a b ⬝ᵥ (bSigma σ *ᵥ Sum.elim a b) = σ * (a ⬝ᵥ a) + σ⁻¹ * (b ⬝ᵥ b) := by
  unfold bSigma
  rw [fromBlocks_mulVec]
  simp [sumElim_dotProduct_sumElim, smul_mulVec, dotProduct_smul]

theorem isSymm_bSigma (σ : ℝ) : (bSigma (d := d) σ).IsSymm := by
  unfold bSigma Matrix.IsSymm
  rw [fromBlocks_transpose]
  simp

/-- `∫ |p + w|² ≥ |U| |p|²` for an `L²` field `w` with zero mean. -/
theorem setIntegral_dotSelf_add_ge {U : Set (PDE.Vec d)} (hUb : Bornology.IsBounded U)
    {w : PDE.Vec d → PDE.Vec d} (hw : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict U))
    (hmean : ∀ i, ∫ x in U, w x i = 0) (p : PDE.Vec d) :
    volume.real U * (p ⬝ᵥ p) ≤ ∫ x in U, (p + w x) ⬝ᵥ (p + w x) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hi : ∀ i, Integrable (fun x => w x i) (volume.restrict U) :=
    fun i => (hw i).integrable one_le_two
  have hsq : ∀ i, Integrable (fun x => w x i ^ 2) (volume.restrict U) :=
    fun i => (hw i).integrable_sq
  have hterm : ∀ i, ∫ x in U, (p i + w x i) * (p i + w x i) =
      volume.real U * (p i * p i) + ∫ x in U, w x i ^ 2 := by
    intro i
    have e : ∀ x, (p i + w x i) * (p i + w x i) = p i * p i + 2 * p i * w x i + w x i ^ 2 := by
      intro x; ring
    simp only [e]
    have h1 : Integrable (fun x => p i * p i + 2 * p i * w x i) (volume.restrict U) :=
      (integrable_const _).add ((hi i).const_mul (2 * p i))
    rw [integral_add h1 (hsq i),
      integral_add (integrable_const _) ((hi i).const_mul (2 * p i)), integral_const,
      integral_const_mul, hmean i]
    simp [smul_eq_mul]
  have hint : ∀ i, Integrable (fun x => (p i + w x i) * (p i + w x i)) (volume.restrict U) :=
    fun i => (((memLp_const (p i)).add (hw i)).integrable_mul ((memLp_const (p i)).add (hw i)))
  simp only [dotProduct, Pi.add_apply]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : 0 ≤ ∑ i, ∫ x in U, w x i ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  linarith only [this]

/-- **`A(U; σ Id) = B_σ`** on a nonempty bounded open set. -/
theorem isCoarseGrained_bSigma {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    IsCoarseGrained U (fun _ => σ • (1 : PDE.Mat d)) (bSigma σ) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  refine ⟨isSymm_bSigma σ, fun p q => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := exists_h10_zero hU
    refine ⟨φ, fun _ => 0, ⟨fun i => memLp_const 0, fun ψ => by simp [PDE.vecDot]⟩, ?_⟩
    simp only [blockMatrix_smul_one hσ.ne', hφ, add_zero]
    rw [setAverage_const (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne]
  · rintro e ⟨φ, g, hg, rfl⟩
    simp only [blockMatrix_smul_one hσ.ne', dotProduct_bSigma_mulVec]
    have h1 := setIntegral_dotSelf_add_ge hUb (fun i => φ.toH1Function.gradMemL2 i)
      (setIntegral_grad_h10_eq_zero hUb φ) p
    have h2 := setIntegral_dotSelf_add_ge hUb hg.1 (setIntegral_solenoidal_eq_zero hU hUb hg) q
    have hai : Integrable (fun x => (p + φ.toH1Function.grad x) ⬝ᵥ (p + φ.toH1Function.grad x))
        (volume.restrict U) :=
      integrable_finsetSum _ fun i _ =>
        (((memLp_const (p i)).add (φ.toH1Function.gradMemL2 i)).integrable_mul
          ((memLp_const (p i)).add (φ.toH1Function.gradMemL2 i)))
    have hbi : Integrable (fun x => (q + g x) ⬝ᵥ (q + g x)) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ =>
        (((memLp_const (q i)).add (hg.1 i)).integrable_mul ((memLp_const (q i)).add (hg.1 i)))
    rw [setAverage_eq, smul_eq_mul, integral_const_mul,
      integral_add (hai.const_mul σ) (hbi.const_mul σ⁻¹), integral_const_mul, integral_const_mul]
    rw [le_inv_mul_iff₀ hV]
    have e1 := mul_le_mul_of_nonneg_left h1 hσ.le
    have e2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hσ.le)
    nlinarith only [e1, e2]

end IsotropicDrift.Foundations
