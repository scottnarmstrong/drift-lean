/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.LABlocks.OpNorm

/-! # Elementary facts on the operator norm of (Section 3) -/

public section

open Set PDE Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem bddAbove_opNorm_image (M : Mat d) :
    BddAbove ((fun ξ => vecEuclideanNorm (matVecMul M ξ)) ''
      {ξ : Vec d | vecEuclideanNorm ξ ≤ 1}) := by
  let K := ∑ i : Fin d, ∑ j : Fin d, |M i j|
  have hK : Foundations.MatOpNormLE M (d * K) := by
    have h : ∀ i j : Fin d, |M i j| ≤ K := fun i j =>
      (Finset.single_le_sum (f := fun k : Fin d => |M i k|)
        (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l : Fin d => ∑ k : Fin d, |M l k|)
          (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg (M l k)) (Finset.mem_univ i))
    simpa only [Foundations.matOpNormLE_iff, Fintype.card_fin] using
      Foundations.opNormLE_of_abs_apply_le h
  refine ⟨d * K, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have hK0 : 0 ≤ (d : ℝ) * K :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact (hK ξ).trans (mul_le_of_le_one_right hK0 hξ)

theorem matOpNorm_nonneg' (M : Mat d) : 0 ≤ matOpNorm M := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨v, _, rfl⟩
  exact vecEuclideanNorm_nonneg _

/-- The operator norm bounds the action of a matrix. -/
theorem opNormLe_matOpNorm (M : Mat d) : OpNormLe M (matOpNorm M) := by
  intro ξ
  rcases (vecEuclideanNorm_nonneg ξ).eq_or_lt with h | h
  · rw [← h, mul_zero]
    have h0 : ξ = 0 := vecEuclideanNorm_eq_zero_iff.mp h.symm
    change vecEuclideanNorm (M *ᵥ ξ) ≤ 0
    rw [h0, mulVec_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  set c := vecEuclideanNorm ξ with hc
  have hu : vecEuclideanNorm (c⁻¹ • ξ) ≤ 1 := by
    rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr h), ← hc, inv_mul_cancel₀ h.ne']
  have hle : vecEuclideanNorm (matVecMul M (c⁻¹ • ξ)) ≤ matOpNorm M :=
    le_csSup (bddAbove_opNorm_image M) ⟨_, hu, rfl⟩
  have heq : matVecMul M (c⁻¹ • ξ) = c⁻¹ • matVecMul M ξ := by
    change M *ᵥ (c⁻¹ • ξ) = c⁻¹ • (M *ᵥ ξ)
    rw [mulVec_smul]
  rw [heq, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h] at hle
  rwa [mul_comm]

theorem matOpNorm_le_of_opNormLe {M : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : OpNormLe M c) :
    matOpNorm M ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨v, hv, rfl⟩
  exact (h v).trans (mul_le_of_le_one_right hc hv)

/-- The operator norm is a continuous function of the matrix. -/
theorem excess_continuous_matOpNorm : Continuous (matOpNorm : Mat d → ℝ) := by
  let N (M : Mat d) : ℝ := d * ∑ i : Fin d, ∑ j : Fin d, |M i j|
  have hN : Continuous N := by
    unfold N
    fun_prop
  have hN0 : ∀ M : Mat d, 0 ≤ N M := fun M =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbound : ∀ M : Mat d, matOpNorm M ≤ N M := by
    intro M
    refine matOpNorm_le_of_opNormLe (hN0 M) ?_
    have h : ∀ i j : Fin d, |M i j| ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| := fun i j =>
      (Finset.single_le_sum (f := fun k : Fin d => |M i k|)
        (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l : Fin d => ∑ k : Fin d, |M l k|)
          (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg (M l k)) (Finset.mem_univ i))
    have h' : Foundations.MatOpNormLE M (N M) := by
      simpa only [Foundations.matOpNormLE_iff, Fintype.card_fin] using
        Foundations.opNormLE_of_abs_apply_le h
    exact fun ξ => h' ξ
  have htri : ∀ M M' : Mat d, matOpNorm M ≤ matOpNorm M' + N (M - M') := by
    intro M M'
    refine matOpNorm_le_of_opNormLe (add_nonneg (matOpNorm_nonneg' _) (hN0 _)) fun ξ => ?_
    have hsplit : matVecMul M ξ = matVecMul M' ξ + matVecMul (M - M') ξ := by
      change M *ᵥ ξ = M' *ᵥ ξ + (M - M') *ᵥ ξ
      rw [sub_mulVec, add_sub_cancel]
    rw [hsplit, add_mul]
    refine (vecEuclideanNorm_add_le _ _).trans (add_le_add (opNormLe_matOpNorm M' ξ) ?_)
    exact (opNormLe_matOpNorm (M - M') ξ).trans
      (mul_le_mul_of_nonneg_right (hbound _) (vecEuclideanNorm_nonneg _))
  rw [continuous_iff_continuousAt]
  intro M₀
  have hlim : Filter.Tendsto (fun M : Mat d => N (M - M₀) + N (M₀ - M)) (nhds M₀) (nhds 0) := by
    have h : Continuous (fun M : Mat d => N (M - M₀) + N (M₀ - M)) :=
      (hN.comp (continuous_id.sub continuous_const)).add
        (hN.comp (continuous_const.sub continuous_id))
    have h0 := h.tendsto M₀
    have he : N (M₀ - M₀) + N (M₀ - M₀) = 0 := by
      simp only [N, sub_self, Matrix.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero,
        add_zero]
    rwa [he] at h0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hlim
  rw [Real.norm_eq_abs, abs_le]
  have h1 := htri M M₀
  have h2 := htri M₀ M
  have h3 := hN0 (M - M₀)
  have h4 := hN0 (M₀ - M)
  constructor <;> linarith only [h1, h2, h3, h4]

end IsotropicDrift.Construction

end
